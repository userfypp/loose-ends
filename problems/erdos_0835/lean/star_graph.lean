module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Erdős #835: the graph `G(M)` of a starter (`cyclic_star_coloring.md`, Section 1)

Let `p ≥ 5` be prime and `q = p - 3`. Points are elements of `ZMod p`, a pair is a `Finset`
of cardinality 2 and a triple one of cardinality 3.

* `IsStarter M`: `M` is a perfect matching of the nonzero elements with exactly one pair of each
  difference `±d`.
* `V M`: the triples that contain no pair of `M`; `StarAdj`: two triples are adjacent if they are
  distinct and share two points or lie in one translation orbit (`translate s t = t + s`);
  `IsProperColoring M c`: `c` is a proper coloring of the graph `G(M)` on `V M` by `Fin (p - 3)`.
* `orbit_card_V`, `card_V_pair_zero`, `card_V_pair_nonzero` (Lemma (a)): every orbit meets
  `V M` in `p - 3` triples, a pair `{0, a}` lies in `p - 3` triples of `V M`, and a pair
  `{a, b} ∉ M` of nonzero points lies in `p - 4`.
* Lemma (b), for a proper coloring `c` with color classes `colorClass M c i` and
  `missedPairs M c i` (the set `N_i`): `existsUnique_class_orbit` (1: each class meets every orbit
  exactly once), `isStarter_missedPairs` (2: `N_i` is a starter; the parts are
  `existsUnique_missedPairs_diff` and the matching property inside), `disjoint_missedPairs_M`,
  `pairwise_disjoint_missedPairs`, `existsUnique_missedPairs` (3: `M` and the `N_i` partition the
  pairs of nonzero points).
* `eq_starPairs_of_neg` (Section 4): a starter closed under negation is `{{x, -x}}`.
-/

@[expose] public section

namespace Erdos835

open Finset

namespace StarGraph

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- The pair-or-set `e` has two points at difference `x`. -/
def HasDiff (e : Finset (ZMod p)) (x : ZMod p) : Prop := ∃ a ∈ e, ∃ b ∈ e, b - a = x

/-- A starter: a perfect matching of the nonzero elements of `ZMod p` with exactly one pair of
each difference. -/
structure IsStarter (M : Finset (Finset (ZMod p))) : Prop where
  card_eq : ∀ m ∈ M, m.card = 2
  zero_notMem : ∀ m ∈ M, (0 : ZMod p) ∉ m
  existsUnique_mem : ∀ x : ZMod p, x ≠ 0 → ∃! m, m ∈ M ∧ x ∈ m
  existsUnique_diff : ∀ x : ZMod p, x ≠ 0 → ∃! m, m ∈ M ∧ HasDiff m x

/-- The translate `t + s`. -/
def translate (s : ZMod p) (t : Finset (ZMod p)) : Finset (ZMod p) := t.image (· + s)

/-- `V M`: the triples containing no pair of `M`. -/
def V (M : Finset (Finset (ZMod p))) : Finset (Finset (ZMod p)) :=
  (univ.powersetCard 3).filter (fun t => ∀ m ∈ M, ¬ m ⊆ t)

/-- Adjacency in `G(M)`: distinct triples that share two points or lie in the same translation
orbit. -/
def StarAdj (t u : Finset (ZMod p)) : Prop :=
  t ≠ u ∧ (2 ≤ (t ∩ u).card ∨ ∃ s, u = translate s t)

/-- `c` is a proper coloring of `G(M)` with `p - 3` colors. -/
def IsProperColoring (M : Finset (Finset (ZMod p))) (c : Finset (ZMod p) → Fin (p - 3)) : Prop :=
  ∀ t ∈ V M, ∀ u ∈ V M, StarAdj t u → c t ≠ c u

/-- The color class `T_i`. -/
def colorClass (M : Finset (Finset (ZMod p))) (c : Finset (ZMod p) → Fin (p - 3)) (i : Fin (p - 3)) :
    Finset (Finset (ZMod p)) :=
  (V M).filter (fun t => c t = i)

section Translate

variable {s s' : ZMod p} {t u : Finset (ZMod p)}

lemma mem_translate {x : ZMod p} : x ∈ translate s t ↔ x - s ∈ t := by
  simp only [translate, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨x - s, h, by ring⟩

lemma translate_translate (r s : ZMod p) (t : Finset (ZMod p)) :
    translate s (translate r t) = translate (r + s) t := by
  ext x; simp only [mem_translate]; rw [show x - s - r = x - (r + s) by ring]

lemma translate_zero (t : Finset (ZMod p)) : translate 0 t = t := by
  ext x; simp [mem_translate]

lemma card_translate (s : ZMod p) (t : Finset (ZMod p)) : (translate s t).card = t.card :=
  card_image_of_injective _ (add_left_injective s)

lemma translate_subset_translate : translate s t ⊆ translate s u ↔ t ⊆ u := by
  constructor
  · intro h x hx
    have := h (mem_translate.mpr (by simpa using hx : x + s - s ∈ t))
    simpa [mem_translate] using this
  · intro h x hx
    exact mem_translate.mpr (h (mem_translate.mp hx))

lemma translate_inj_set : translate s t = translate s u ↔ t = u := by
  constructor
  · intro h
    exact Subset.antisymm (translate_subset_translate.mp h.subset)
      (translate_subset_translate.mp h.superset)
  · rintro rfl; rfl

lemma translate_eq_self (hne : t.Nonempty) (hc : t.card < p) (h : translate s t = t) :
    s = 0 := by
  by_contra hs
  have hall : ∀ n : ℕ, ∀ x ∈ t, x + n * s ∈ t := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have h1 := ih x hx
      have h2 : x + n * s + s ∈ translate s t := mem_translate.mpr (by simpa using h1)
      rw [h] at h2
      simpa [add_mul, add_assoc] using h2
  obtain ⟨x0, hx0⟩ := hne
  have huniv : t = univ := by
    refine eq_univ_of_forall fun y => ?_
    have := hall (s⁻¹ * (y - x0)).val x0 hx0
    have key : s⁻¹ * (y - x0) * s = y - x0 := by rw [mul_right_comm, inv_mul_cancel₀ hs, one_mul]
    rwa [ZMod.natCast_zmod_val, key, add_sub_cancel] at this
  rw [huniv, card_univ, ZMod.card] at hc
  exact lt_irrefl _ hc

lemma translate_inj (hne : t.Nonempty) (hc : t.card < p) (h : translate s t = translate s' t) :
    s = s' := by
  have h1 : translate (s - s') t = t := by
    have := congrArg (translate (-s')) h
    rw [translate_translate, translate_translate] at this
    simpa [translate_zero, sub_eq_add_neg] using this
  have := translate_eq_self hne hc h1
  exact sub_eq_zero.mp this

end Translate

section Starter

variable {M : Finset (Finset (ZMod p))} {e m : Finset (ZMod p)} {x y a b : ZMod p}

lemma two_ne_zero_zmod (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

lemma pair_eq_of_mem (hc : e.card = 2) (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    e = {a, b} := by
  refine (eq_of_subset_of_card_le ?_ (by rw [hc, card_pair hab])).symm
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ha
  · rw [mem_singleton] at hz; rw [hz]; exact hb

lemma mem_V {t : Finset (ZMod p)} : t ∈ V M ↔ t.card = 3 ∧ ∀ m ∈ M, ¬ m ⊆ t := by
  simp [V, mem_powersetCard]

lemma IsStarter.exists_mate (hM : IsStarter M) (hx : x ≠ 0) :
    ∃ y, y ≠ x ∧ ({x, y} : Finset (ZMod p)) ∈ M := by
  obtain ⟨m, ⟨hmM, hxm⟩, -⟩ := hM.existsUnique_mem x hx
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hM.card_eq m hmM)
  rcases mem_insert.mp hxm with rfl | hxb
  · exact ⟨b, hab.symm, hmM⟩
  · rw [mem_singleton] at hxb; subst hxb
    exact ⟨a, hab, by rwa [pair_comm]⟩

/-- The partner of `x` in the starter `M` (junk value `0` at `0`). -/
noncomputable def IsStarter.mate (hM : IsStarter M) (x : ZMod p) : ZMod p :=
  if hx : x ≠ 0 then (hM.exists_mate hx).choose else 0

lemma IsStarter.mate_spec (hM : IsStarter M) (hx : x ≠ 0) :
    hM.mate x ≠ x ∧ ({x, hM.mate x} : Finset (ZMod p)) ∈ M := by
  unfold IsStarter.mate
  split_ifs
  exact (hM.exists_mate hx).choose_spec

lemma IsStarter.ne_zero_of_mem (hM : IsStarter M) (hm : m ∈ M) (hx : x ∈ m) : x ≠ 0 :=
  fun h => hM.zero_notMem m hm (h ▸ hx)

lemma IsStarter.eq_pair_of_mem (hM : IsStarter M) (hm : m ∈ M) (hx : x ∈ m) :
    m = {x, hM.mate x} := by
  have hx0 := hM.ne_zero_of_mem hm hx
  obtain ⟨-, h2⟩ := hM.mate_spec hx0
  obtain ⟨m', -, huniq⟩ := hM.existsUnique_mem x hx0
  exact (huniq m ⟨hm, hx⟩).trans (huniq _ ⟨h2, by simp⟩).symm

lemma IsStarter.mate_ne_zero (hM : IsStarter M) (hx : x ≠ 0) : hM.mate x ≠ 0 :=
  hM.ne_zero_of_mem (hM.mate_spec hx).2 (by simp)

lemma IsStarter.mate_mate (hM : IsStarter M) (hx : x ≠ 0) : hM.mate (hM.mate x) = x := by
  obtain ⟨h1, h2⟩ := hM.mate_spec hx
  have h3 := hM.eq_pair_of_mem h2 (x := hM.mate x) (by simp)
  have : x ∈ ({hM.mate x, hM.mate (hM.mate x)} : Finset (ZMod p)) := by rw [← h3]; simp
  rcases mem_insert.mp this with h | h
  · exact absurd h.symm h1
  · exact (mem_singleton.mp h).symm

lemma IsStarter.mate_injOn (hM : IsStarter M) :
    Set.InjOn hM.mate {x : ZMod p | x ≠ 0} := by
  intro x hx y hy h
  rw [← hM.mate_mate hx, ← hM.mate_mate hy]
  exact congrArg _ h

lemma IsStarter.existsUnique_translate_mem (hM : IsStarter M) (hp : 5 ≤ p)
    (he : e.card = 2) : ∃! s, translate s e ∈ M := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨m, ⟨hmM, c, hc, c', hc', hcc⟩, huniq⟩ := hM.existsUnique_diff (b - a) hd
  have hne : c ≠ c' := by
    rintro rfl
    exact hd (by rw [← hcc, sub_self])
  have hm : m = {c, c'} := pair_eq_of_mem (hM.card_eq m hmM) hc hc' hne
  have hc'eq : c' = c + (b - a) := by rw [← hcc]; ring
  have hlt : ({a, b} : Finset (ZMod p)).card < p := by
    rw [card_pair hab]; omega
  have hnon : ({a, b} : Finset (ZMod p)).Nonempty := ⟨a, by simp⟩
  have htr : translate (c - a) {a, b} = m := by
    have h1 : a + (c - a) = c := by ring
    have h2 : b + (c - a) = c' := by rw [hc'eq]; ring
    simp only [translate, image_insert, image_singleton, h1, h2, hm]
  refine ⟨c - a, by show translate (c - a) {a, b} ∈ M; rw [htr]; exact hmM, ?_⟩
  intro s' hs'
  have hdiff : HasDiff (translate s' {a, b}) (b - a) :=
    ⟨a + s', mem_translate.mpr (by simp), b + s', mem_translate.mpr (by simp), by ring⟩
  have h := huniq _ ⟨hs', hdiff⟩
  exact translate_inj hnon hlt (h.trans htr.symm)

/-- The number of translates of a triple that leave `V M` is 3. -/
lemma card_bad_translates (hM : IsStarter M) (hp : 5 ≤ p) {t : Finset (ZMod p)}
    (ht : t.card = 3) :
    (univ.filter (fun s : ZMod p => translate s t ∉ V M)).card = 3 := by
  have hset : univ.filter (fun s : ZMod p => translate s t ∉ V M) =
      (t.powersetCard 2).biUnion (fun e => univ.filter (fun s : ZMod p => translate s e ∈ M)) := by
    ext s
    rw [mem_filter, mem_biUnion]
    simp only [mem_univ, true_and, mem_powersetCard, mem_filter]
    have key : translate s t ∉ V M ↔ ∃ m ∈ M, m ⊆ translate s t := by
      rw [mem_V, card_translate, ht]; simp
    rw [key]
    constructor
    · rintro ⟨m, hm, hmt⟩
      refine ⟨translate (-s) m, ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        have h1 := mem_translate.mp hz
        have h2 := mem_translate.mp (hmt h1)
        have h3 : z - -s - s = z := by ring
        rwa [h3] at h2
      · rw [card_translate, hM.card_eq m hm]
      · rw [translate_translate]; simpa [translate_zero] using hm
    · rintro ⟨e, ⟨het, hce⟩, hes⟩
      exact ⟨translate s e, hes, translate_subset_translate.mpr het⟩
  have hone : ∀ e ∈ t.powersetCard 2,
      (univ.filter (fun s : ZMod p => translate s e ∈ M)).card = 1 := by
    intro e he
    rw [mem_powersetCard] at he
    obtain ⟨s, hs, hu⟩ := hM.existsUnique_translate_mem hp he.2
    rw [card_eq_one]
    refine ⟨s, ?_⟩
    ext s'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => hu s' h, fun h => h ▸ hs⟩
  have hdisj : ∀ e1 ∈ t.powersetCard 2, ∀ e2 ∈ t.powersetCard 2, e1 ≠ e2 →
      Disjoint (univ.filter (fun s : ZMod p => translate s e1 ∈ M))
        (univ.filter (fun s : ZMod p => translate s e2 ∈ M)) := by
    intro e1 he1 e2 he2 hne
    rw [mem_powersetCard] at he1 he2
    rw [disjoint_left]
    intro s hs1 hs2
    simp only [mem_filter, mem_univ, true_and] at hs1 hs2
    have hun : (e1 ∪ e2).card ≤ 3 := ht ▸ card_le_card (union_subset he1.1 he2.1)
    have hcu := card_union_add_card_inter e1 e2
    rw [he1.2, he2.2] at hcu
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (e1 ∩ e2).card by omega)
    rw [mem_inter] at hz
    have hz0 : z + s ≠ 0 := hM.ne_zero_of_mem hs1 (mem_translate.mpr (by simpa using hz.1))
    obtain ⟨m, -, hmu⟩ := hM.existsUnique_mem (z + s) hz0
    have h1 := hmu _ ⟨hs1, mem_translate.mpr (by simpa using hz.1)⟩
    have h2 := hmu _ ⟨hs2, mem_translate.mpr (by simpa using hz.2)⟩
    exact hne (translate_inj_set.mp (h1.trans h2.symm))
  rw [hset, card_biUnion hdisj, sum_const_nat hone, card_powersetCard, ht]
  simp

/-- Lemma (a), first part: every translation orbit of triples meets `V M` in exactly `p - 3`
triples. -/
theorem orbit_card_V (hM : IsStarter M) (hp : 5 ≤ p) {t : Finset (ZMod p)} (ht : t.card = 3) :
    ((V M).filter (fun u => ∃ s, u = translate s t)).card = p - 3 := by
  have hset : (V M).filter (fun u => ∃ s, u = translate s t) =
      (univ.filter (fun s : ZMod p => translate s t ∈ V M)).image (fun s => translate s t) := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, s, rfl⟩; exact ⟨s, hu, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, s, rfl⟩
  have hinj : Function.Injective (fun s : ZMod p => translate s t) := by
    intro s s' h
    exact translate_inj (card_pos.mp (by omega)) (by rw [ht]; omega) h
  rw [hset, card_image_of_injective _ hinj]
  have h1 := card_filter_add_card_filter_not
    (s := (univ : Finset (ZMod p))) (fun s : ZMod p => translate s t ∈ V M)
  rw [card_bad_translates hM hp ht, card_univ, ZMod.card] at h1
  omega

/-- The number of triples of `V M` through a pair `e ∉ M`, in terms of the number of nonzero
points of `e`. -/
lemma card_V_supersets (hM : IsStarter M) (he : e.card = 2) (heM : e ∉ M) :
    ((V M).filter (fun u => e ⊆ u)).card = p - 2 - (e.erase 0).card := by
  set B : Finset (ZMod p) := (e.erase 0).image hM.mate with hB
  have hBe : B ⊆ univ \ e := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    rw [mem_erase] at hy
    simp only [mem_sdiff, mem_univ, true_and]
    intro hmem
    obtain ⟨h1, h2⟩ := hM.mate_spec hy.1
    apply heM
    have : ({y, hM.mate y} : Finset (ZMod p)) = e :=
      eq_of_subset_of_card_le (by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hy.2
        · rw [mem_singleton.mp hz]; exact hmem) (by rw [he, card_pair h1.symm])
    rwa [← this]
  have hBcard : B.card = (e.erase 0).card :=
    card_image_of_injOn (fun x hx y hy h => hM.mate_injOn (by simpa using (mem_erase.mp hx).1)
      (by simpa using (mem_erase.mp hy).1) h)
  have hbad : ∀ x ∉ e, (∃ m ∈ M, m ⊆ insert x e) ↔ x ∈ B := by
    intro x hx
    constructor
    · rintro ⟨m, hmM, hmx⟩
      have hxm : x ∈ m := by
        by_contra hxm
        have : m ⊆ e := by
          intro z hz
          rcases mem_insert.mp (hmx hz) with rfl | h
          · exact absurd hz hxm
          · exact h
        exact heM (by rwa [eq_of_subset_of_card_le this (by rw [he, hM.card_eq m hmM])] at hmM)
      have hx0 := hM.ne_zero_of_mem hmM hxm
      obtain ⟨h1, h2⟩ := hM.mate_spec hx0
      have hmeq := hM.eq_pair_of_mem hmM hxm
      have hmate : hM.mate x ∈ e := by
        have : hM.mate x ∈ m := by rw [hmeq]; simp
        rcases mem_insert.mp (hmx this) with h | h
        · exact absurd h h1
        · exact h
      refine mem_image.mpr ⟨hM.mate x, mem_erase.mpr ⟨hM.mate_ne_zero hx0, hmate⟩, ?_⟩
      exact hM.mate_mate hx0
    · intro hxB
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hxB
      rw [mem_erase] at hy
      refine ⟨{y, hM.mate y}, (hM.mate_spec hy.1).2, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_insert_of_mem hy.2
      · rw [mem_singleton.mp hz]; exact mem_insert_self _ _
  -- bijection with the points outside `e` that do not lie in `B`
  have hcard : ((V M).filter (fun u => e ⊆ u)).card = ((univ \ e) \ B).card := by
    symm
    refine card_bij (fun x _ => insert x e) ?_ ?_ ?_
    · intro x hx
      rw [mem_sdiff, mem_sdiff] at hx
      rw [mem_filter, mem_V]
      refine ⟨⟨?_, ?_⟩, subset_insert _ _⟩
      · rw [card_insert_of_notMem (by simpa using hx.1.2), he]
      · intro m hm hmx
        exact hx.2 ((hbad x (by simpa using hx.1.2)).mp ⟨m, hm, hmx⟩)
    · intro x hx y hy h
      rw [mem_sdiff, mem_sdiff] at hx hy
      have : x ∈ insert y e := h ▸ mem_insert_self x e
      rcases mem_insert.mp this with h' | h'
      · exact h'
      · exact absurd h' (by simpa using hx.1.2)
    · intro u hu
      rw [mem_filter, mem_V] at hu
      obtain ⟨⟨hu3, hum⟩, heu⟩ := hu
      have hcd : (u \ e).card = 1 := by rw [card_sdiff_of_subset heu, hu3, he]
      obtain ⟨x, hx⟩ := card_eq_one.mp hcd
      have hxu : x ∈ u \ e := by rw [hx]; simp
      rw [mem_sdiff] at hxu
      have hueq : u = insert x e := by
        ext z
        constructor
        · intro hz
          by_cases hze : z ∈ e
          · exact mem_insert_of_mem hze
          · have : z ∈ u \ e := mem_sdiff.mpr ⟨hz, hze⟩
            rw [hx, mem_singleton] at this
            rw [this]; exact mem_insert_self _ _
        · intro hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hxu.1
          · exact heu hz
      refine ⟨x, ?_, hueq.symm⟩
      rw [mem_sdiff, mem_sdiff]
      refine ⟨⟨mem_univ _, hxu.2⟩, fun hxB => ?_⟩
      obtain ⟨m, hm, hmx⟩ := (hbad x hxu.2).mpr hxB
      exact hum m hm (hueq ▸ hmx)
  rw [hcard, card_sdiff_of_subset hBe, hBcard, card_sdiff_of_subset (subset_univ e), card_univ,
    ZMod.card, he]

/-- Lemma (a), second part: a pair `{0, a}` lies in `p - 3` triples of `V M`. -/
theorem card_V_pair_zero (hM : IsStarter M) (ha : a ≠ 0) :
    ((V M).filter (fun u => ({0, a} : Finset (ZMod p)) ⊆ u)).card = p - 3 := by
  have h2 : ({0, a} : Finset (ZMod p)).card = 2 := card_pair ha.symm
  have hM0 : ({0, a} : Finset (ZMod p)) ∉ M := fun h => hM.zero_notMem _ h (by simp)
  rw [card_V_supersets hM h2 hM0, erase_insert (by simpa using ha.symm), card_singleton]
  omega

/-- Lemma (a), third part: a pair `{a, b} ∉ M` with `a, b ≠ 0` lies in `p - 4 = q - 1` triples
of `V M`. -/
theorem card_V_pair_nonzero (hM : IsStarter M) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hM' : ({a, b} : Finset (ZMod p)) ∉ M) :
    ((V M).filter (fun u => ({a, b} : Finset (ZMod p)) ⊆ u)).card = p - 4 := by
  have h2 : ({a, b} : Finset (ZMod p)).card = 2 := card_pair hab
  have h0 : (0 : ZMod p) ∉ ({a, b} : Finset (ZMod p)) := by simp [ha.symm, hb.symm]
  rw [card_V_supersets hM h2 hM', erase_eq_of_notMem h0, h2]
  omega

end Starter

section Coloring

variable {M : Finset (Finset (ZMod p))} {c : Finset (ZMod p) → Fin (p - 3)}
  {e t u : Finset (ZMod p)} {a b x : ZMod p} {i j : Fin (p - 3)}

lemma mem_colorClass : u ∈ colorClass M c i ↔ u ∈ V M ∧ c u = i := by
  simp [colorClass]

/-- The pair `e` is covered by a triple of the class `T_i`. -/
def Covered (M : Finset (Finset (ZMod p))) (c : Finset (ZMod p) → Fin (p - 3))
    (i : Fin (p - 3)) (e : Finset (ZMod p)) : Prop :=
  ∃ u ∈ colorClass M c i, e ⊆ u

/-- `N_i`: the pairs of nonzero points, not in `M`, covered by no triple of `T_i`. -/
def missedPairs (M : Finset (Finset (ZMod p))) (c : Finset (ZMod p) → Fin (p - 3))
    (i : Fin (p - 3)) : Finset (Finset (ZMod p)) :=
  (univ.powersetCard 2).filter (fun e => 0 ∉ e ∧ e ∉ M ∧ ∀ u ∈ colorClass M c i, ¬ e ⊆ u)

lemma mem_missedPairs : e ∈ missedPairs M c i ↔
    e.card = 2 ∧ 0 ∉ e ∧ e ∉ M ∧ ∀ u ∈ colorClass M c i, ¬ e ⊆ u := by
  simp [missedPairs, mem_powersetCard]

/-- Triples of `V M` through a common pair are adjacent. -/
lemma adj_of_pair (he : e.card = 2) (hne : t ≠ u) (ht : e ⊆ t) (hu : e ⊆ u) : StarAdj t u :=
  ⟨hne, Or.inl (he ▸ card_le_card (subset_inter ht hu))⟩

/-- Two triples of one color class cannot share a pair. -/
lemma eq_of_pair (hc : IsProperColoring M c) (he : e.card = 2) (ht : t ∈ colorClass M c i)
    (hu : u ∈ colorClass M c i) (het : e ⊆ t) (heu : e ⊆ u) : t = u := by
  by_contra hne
  rw [mem_colorClass] at ht hu
  exact hc t ht.1 u hu.1 (adj_of_pair he hne het heu) (ht.2.trans hu.2.symm)

/-- The coloring is injective on the triples of `V M` through a given pair. -/
lemma card_image_color_supersets (hc : IsProperColoring M c) (he : e.card = 2) :
    (((V M).filter (fun u => e ⊆ u)).image c).card = ((V M).filter (fun u => e ⊆ u)).card := by
  refine card_image_of_injOn ?_
  intro t ht u hu h
  rw [coe_filter] at ht hu
  by_contra hne
  exact hc t ht.1 u hu.1 (adj_of_pair he hne ht.2 hu.2) h

/-- Every class `T_i` covers every pair `{0, a}`. -/
lemma covered_zero (hM : IsStarter M) (hc : IsProperColoring M c) (ha : a ≠ 0) (i : Fin (p - 3)) :
    Covered M c i {0, a} := by
  have h2 : ({0, a} : Finset (ZMod p)).card = 2 := card_pair ha.symm
  have h1 := card_image_color_supersets hc h2
  rw [card_V_pair_zero hM ha] at h1
  have hu : ((V M).filter (fun u => ({0, a} : Finset (ZMod p)) ⊆ u)).image c = univ :=
    eq_univ_of_card _ (by rw [h1, Fintype.card_fin])
  have : i ∈ ((V M).filter (fun u => ({0, a} : Finset (ZMod p)) ⊆ u)).image c := by
    rw [hu]; exact mem_univ i
  obtain ⟨u, hu, rfl⟩ := mem_image.mp this
  rw [mem_filter] at hu
  exact ⟨u, mem_colorClass.mpr ⟨hu.1, rfl⟩, hu.2⟩

/-- For a pair `e = {a, b} ∉ M` of nonzero points, exactly one color class misses `e`. -/
lemma existsUnique_missing (hM : IsStarter M) (hp : 5 ≤ p) (hc : IsProperColoring M c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hM' : ({a, b} : Finset (ZMod p)) ∉ M) :
    ∃! i, ¬ Covered M c i {a, b} := by
  have h2 : ({a, b} : Finset (ZMod p)).card = 2 := card_pair hab
  have h1 := card_image_color_supersets hc h2
  rw [card_V_pair_nonzero hM ha hb hab hM'] at h1
  have hcompl := card_compl (((V M).filter (fun u => ({a, b} : Finset (ZMod p)) ⊆ u)).image c)
  rw [h1, Fintype.card_fin] at hcompl
  obtain ⟨i, hi⟩ := card_eq_one.mp (show (((V M).filter
      (fun u => ({a, b} : Finset (ZMod p)) ⊆ u)).image c)ᶜ.card = 1 by omega)
  have key : ∀ j, ¬ Covered M c j {a, b} ↔
      j ∈ (((V M).filter (fun u => ({a, b} : Finset (ZMod p)) ⊆ u)).image c)ᶜ := by
    intro j
    rw [mem_compl, mem_image]
    unfold Covered
    constructor
    · intro hj ⟨u, hu, hcu⟩
      rw [mem_filter] at hu
      exact hj ⟨u, mem_colorClass.mpr ⟨hu.1, hcu⟩, hu.2⟩
    · intro hj ⟨u, hu, hsub⟩
      rw [mem_colorClass] at hu
      exact hj ⟨u, mem_filter.mpr ⟨hu.1, hsub⟩, hu.2⟩
  refine ⟨i, (key i).mpr (by rw [hi]; simp), fun j hj => ?_⟩
  have := (key j).mp hj
  rw [hi, mem_singleton] at this
  exact this

lemma orbit_injOn (hc : IsProperColoring M c) {t : Finset (ZMod p)} :
    Set.InjOn c ↑((V M).filter (fun u => ∃ s, u = translate s t)) := by
  intro u hu u' hu' h
  rw [coe_filter] at hu hu'
  obtain ⟨hu, s, rfl⟩ := hu
  obtain ⟨hu', s', rfl⟩ := hu'
  by_contra hne
  refine hc _ hu _ hu' ⟨hne, Or.inr ⟨s' - s, ?_⟩⟩ h
  rw [translate_translate]; congr 1; ring

/-- Lemma (b)(1): every class `T_i` meets every translation orbit of triples in exactly one
triple. -/
theorem existsUnique_class_orbit (hM : IsStarter M) (hp : 5 ≤ p) (hc : IsProperColoring M c)
    (i : Fin (p - 3)) (ht : t.card = 3) :
    ∃! u, u ∈ colorClass M c i ∧ ∃ s, u = translate s t := by
  have hcard := card_image_of_injOn (orbit_injOn (M := M) (c := c) (t := t) hc)
  rw [orbit_card_V hM hp ht] at hcard
  have hu : ((V M).filter (fun u => ∃ s, u = translate s t)).image c = univ :=
    eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
  have : i ∈ ((V M).filter (fun u => ∃ s, u = translate s t)).image c := by
    rw [hu]; exact mem_univ i
  obtain ⟨u, hu, rfl⟩ := mem_image.mp this
  rw [mem_filter] at hu
  refine ⟨u, ⟨mem_colorClass.mpr ⟨hu.1, rfl⟩, hu.2⟩, ?_⟩
  rintro u' ⟨hu', hu'o⟩
  rw [mem_colorClass] at hu'
  exact orbit_injOn (M := M) (c := c) (t := t) hc
    (by rw [coe_filter]; exact ⟨hu'.1, hu'o⟩) (by rw [coe_filter]; exact hu) hu'.2

/-- Lemma (b)(3): `N_i` is disjoint from `M`. -/
theorem disjoint_missedPairs_M (i : Fin (p - 3)) : Disjoint M (missedPairs M c i) := by
  rw [disjoint_left]
  intro e he hN
  exact (mem_missedPairs.mp hN).2.2.1 he

/-- Lemma (b)(3): a pair of nonzero points outside `M` lies in exactly one `N_i`. -/
theorem existsUnique_missedPairs (hM : IsStarter M) (hp : 5 ≤ p) (hc : IsProperColoring M c)
    (he : e.card = 2) (h0 : 0 ∉ e) (heM : e ∉ M) : ∃! i, e ∈ missedPairs M c i := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
  have ha : a ≠ 0 := fun h => h0 (by simp [h])
  have hb : b ≠ 0 := fun h => h0 (by simp [h])
  have := existsUnique_missing hM hp hc ha hb hab heM
  convert this using 3
  rw [mem_missedPairs]
  simp only [Covered, not_exists, not_and]
  exact ⟨fun h => h.2.2.2, fun h => ⟨he, h0, heM, h⟩⟩

/-- Lemma (b)(3): the sets `N_i` are pairwise disjoint. -/
theorem pairwise_disjoint_missedPairs (hM : IsStarter M) (hp : 5 ≤ p)
    (hc : IsProperColoring M c) (hij : i ≠ j) :
    Disjoint (missedPairs M c i) (missedPairs M c j) := by
  rw [disjoint_left]
  intro e hi hj
  have hi' := mem_missedPairs.mp hi
  have hj' := mem_missedPairs.mp hj
  obtain ⟨k, -, hk⟩ := existsUnique_missedPairs hM hp hc hi'.1 hi'.2.1 hi'.2.2.1
  exact hij ((hk i hi).trans (hk j hj).symm)

instance (e : Finset (ZMod p)) (x : ZMod p) : Decidable (HasDiff e x) := by
  unfold HasDiff; infer_instance

instance (M : Finset (Finset (ZMod p))) (c : Finset (ZMod p) → Fin (p - 3)) (i : Fin (p - 3)) :
    DecidablePred (Covered M c i) := by
  intro e; unfold Covered; infer_instance

/-- The pairs with two points at difference `d`. -/
def diffPairs (d : ZMod p) : Finset (Finset (ZMod p)) :=
  (univ.powersetCard 2).filter (fun e => HasDiff e d)

/-- The number of pairs of `D_d` inside the triple `u`. -/
def cnt (d : ZMod p) (u : Finset (ZMod p)) : ℕ := ((diffPairs d).filter (· ⊆ u)).card

lemma mem_diffPairs {d : ZMod p} : e ∈ diffPairs d ↔ e.card = 2 ∧ HasDiff e d := by
  simp [diffPairs, mem_powersetCard]

lemma hasDiff_translate {s d : ZMod p} : HasDiff (translate s e) d ↔ HasDiff e d := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a - s, mem_translate.mp ha, b - s, mem_translate.mp hb, by rw [← h]; ring⟩
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨a + s, mem_translate.mpr (by simpa using ha), b + s,
      mem_translate.mpr (by simpa using hb), by rw [← h]; ring⟩

lemma card_diffPairs (hp : 5 ≤ p) {d : ZMod p} (hd : d ≠ 0) : (diffPairs d).card = p := by
  have h2 := two_ne_zero_zmod hp (p := p)
  have hset : diffPairs d = univ.image (fun a : ZMod p => ({a, a + d} : Finset (ZMod p))) := by
    ext e
    rw [mem_diffPairs, mem_image]
    constructor
    · rintro ⟨hc, a, ha, b, hb, hab⟩
      have hne : a ≠ b := by rintro rfl; exact hd (by rw [← hab, sub_self])
      refine ⟨a, mem_univ _, ?_⟩
      rw [pair_eq_of_mem hc ha hb hne, ← hab]; congr 2; ring
    · rintro ⟨a, -, rfl⟩
      exact ⟨card_pair (by simpa using hd), a, by simp, a + d, by simp, by ring⟩
  rw [hset, card_image_of_injective, card_univ, ZMod.card]
  intro a b h
  have h' : ({a, a + d} : Finset (ZMod p)) = {b, b + d} := h
  have h1 : a ∈ ({b, b + d} : Finset (ZMod p)) := by rw [← h']; simp
  have h2' : a + d ∈ ({b, b + d} : Finset (ZMod p)) := by rw [← h']; simp
  rcases mem_insert.mp h1 with h1 | h1
  · exact h1
  · rcases mem_insert.mp h2' with h3 | h3
    · exfalso
      rw [mem_singleton] at h1
      have : (2 : ZMod p) * d = 0 := by
        have : b + d + d = b := by rw [← h1]; exact h3
        linear_combination this
      exact absurd ((mul_eq_zero.mp this).resolve_right hd) h2
    · rw [mem_singleton] at h1 h3
      exact add_right_cancel h3

lemma cnt_translate (s d : ZMod p) (u : Finset (ZMod p)) : cnt d (translate s u) = cnt d u := by
  unfold cnt
  symm
  refine card_bij (fun e _ => translate s e) ?_ ?_ ?_
  · intro e he
    rw [mem_filter, mem_diffPairs] at he ⊢
    exact ⟨⟨by rw [card_translate, he.1.1], hasDiff_translate.mpr he.1.2⟩,
      translate_subset_translate.mpr he.2⟩
  · intro e _ e' _ h
    exact translate_inj_set.mp h
  · intro e' he'
    rw [mem_filter, mem_diffPairs] at he'
    refine ⟨translate (-s) e', ?_, ?_⟩
    · rw [mem_filter, mem_diffPairs]
      refine ⟨⟨by rw [card_translate, he'.1.1], hasDiff_translate.mpr he'.1.2⟩, ?_⟩
      have := translate_subset_translate (s := -s) |>.mpr he'.2
      rwa [translate_translate, add_neg_cancel, translate_zero] at this
    · rw [translate_translate, neg_add_cancel, translate_zero]

lemma doubleCount {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ a ∈ S, (T.filter (r a)).card = ∑ b ∈ T, (S.filter (fun a => r a b)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

lemma existsUnique_of_card_filter {α : Type*} {S : Finset α} {P : α → Prop} [DecidablePred P]
    (h : (S.filter P).card = 1) : ∃! m, m ∈ S ∧ P m := by
  obtain ⟨m, hm⟩ := card_eq_one.mp h
  have hmm : m ∈ S.filter P := by rw [hm]; simp
  rw [mem_filter] at hmm
  refine ⟨m, hmm, fun y hy => ?_⟩
  have : y ∈ S.filter P := mem_filter.mpr hy
  rw [hm, mem_singleton] at this
  exact this

lemma card_triples_supersets (he : e.card = 2) :
    ((univ.powersetCard 3).filter (fun u : Finset (ZMod p) => e ⊆ u)).card = p - 2 := by
  have : ((univ.powersetCard 3).filter (fun u : Finset (ZMod p) => e ⊆ u)).card =
      (univ \ e).card := by
    symm
    refine card_bij (fun x _ => insert x e) ?_ ?_ ?_
    · intro x hx
      rw [mem_sdiff] at hx
      rw [mem_filter, mem_powersetCard]
      exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hx.2, he]⟩, subset_insert _ _⟩
    · intro x hx y hy h
      rw [mem_sdiff] at hx hy
      have : x ∈ insert y e := h ▸ mem_insert_self x e
      rcases mem_insert.mp this with h' | h'
      · exact h'
      · exact absurd h' hx.2
    · intro u hu
      rw [mem_filter, mem_powersetCard] at hu
      obtain ⟨⟨-, hu3⟩, heu⟩ := hu
      have hcd : (u \ e).card = 1 := by rw [card_sdiff_of_subset heu, hu3, he]
      obtain ⟨x, hx⟩ := card_eq_one.mp hcd
      have hxu : x ∈ u \ e := by rw [hx]; simp
      rw [mem_sdiff] at hxu
      refine ⟨x, mem_sdiff.mpr ⟨mem_univ _, hxu.2⟩, ?_⟩
      ext z
      constructor
      · intro hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hxu.1
        · exact heu hz
      · intro hz
        by_cases hze : z ∈ e
        · exact mem_insert_of_mem hze
        · have : z ∈ u \ e := mem_sdiff.mpr ⟨hz, hze⟩
          rw [hx, mem_singleton] at this
          rw [this]; exact mem_insert_self _ _
  rw [this, card_sdiff_of_subset (subset_univ e), card_univ, ZMod.card, he]

lemma sum_cnt_triples (hp : 5 ≤ p) {d : ZMod p} (hd : d ≠ 0) :
    ∑ u ∈ (univ : Finset (ZMod p)).powersetCard 3, cnt d u = p * (p - 2) := by
  unfold cnt
  rw [doubleCount (univ.powersetCard 3) (diffPairs d) (fun u e => e ⊆ u)]
  rw [sum_congr rfl (g := fun _ => p - 2)]
  · rw [sum_const, smul_eq_mul, card_diffPairs hp hd]
  · intro e he
    exact card_triples_supersets (mem_diffPairs.mp he).1

lemma sum_cnt_class (hM : IsStarter M) (hp : 5 ≤ p) (hc : IsProperColoring M c)
    (i : Fin (p - 3)) {d : ZMod p} (hd : d ≠ 0) :
    ∑ u ∈ colorClass M c i, cnt d u = p - 2 := by
  have hbij : ∑ x ∈ colorClass M c i ×ˢ (univ : Finset (ZMod p)),
      cnt d (translate x.2 x.1) = ∑ t ∈ (univ : Finset (ZMod p)).powersetCard 3, cnt d t := by
    refine sum_bij (fun x _ => translate x.2 x.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [mem_product, mem_colorClass] at hx
      rw [mem_powersetCard, card_translate]
      exact ⟨subset_univ _, (mem_V.mp hx.1.1).1⟩
    · rintro ⟨u, s⟩ hx ⟨u', s'⟩ hx' h
      rw [mem_product, mem_colorClass] at hx hx'
      simp only at h
      have hu3 : u.card = 3 := (mem_V.mp hx.1.1).1
      have hu' : u' = translate (s + -s') u := by
        have := congrArg (translate (-s')) h
        rw [translate_translate, translate_translate, add_neg_cancel, translate_zero] at this
        exact this.symm
      obtain ⟨w, -, hw⟩ := existsUnique_class_orbit hM hp hc i hu3
      have h1 := hw u ⟨mem_colorClass.mpr ⟨hx.1.1, hx.1.2⟩, 0, (translate_zero u).symm⟩
      have h2 := hw u' ⟨mem_colorClass.mpr ⟨hx'.1.1, hx'.1.2⟩, s + -s', hu'⟩
      have huu : u = u' := h1.trans h2.symm
      subst huu
      have := translate_inj (card_pos.mp (by omega)) (by omega) h
      simp [this]
    · intro t ht
      rw [mem_powersetCard] at ht
      obtain ⟨u, ⟨hu, s, hs⟩, -⟩ := existsUnique_class_orbit hM hp hc i ht.2
      refine ⟨(u, -s), ?_, ?_⟩
      · rw [mem_product]; exact ⟨hu, mem_univ _⟩
      · simp only
        rw [hs, translate_translate, add_neg_cancel, translate_zero]
  have hsum : ∑ x ∈ colorClass M c i ×ˢ (univ : Finset (ZMod p)), cnt d (translate x.2 x.1) =
      p * ∑ u ∈ colorClass M c i, cnt d u := by
    simp only [cnt_translate]
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    show ∑ _y : ZMod p, cnt d u = p * cnt d u
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  rw [hbij, sum_cnt_triples hp hd] at hsum
  exact (Nat.eq_of_mul_eq_mul_left (by omega) hsum).symm

lemma card_class_supersets_le (hc : IsProperColoring M c) (he : e.card = 2) (i : Fin (p - 3)) :
    ((colorClass M c i).filter (fun u => e ⊆ u)).card = if Covered M c i e then 1 else 0 := by
  split_ifs with h
  · obtain ⟨u, hu, hsub⟩ := h
    rw [card_eq_one]
    refine ⟨u, ?_⟩
    ext v
    simp only [mem_filter, mem_singleton]
    exact ⟨fun hv => eq_of_pair hc he hv.1 hu hv.2 hsub, fun hv => hv ▸ ⟨hu, hsub⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu hsub
    exact h ⟨u, hu, hsub⟩

lemma sum_cnt_eq_card_covered (hc : IsProperColoring M c) (i : Fin (p - 3)) (d : ZMod p) :
    ∑ u ∈ colorClass M c i, cnt d u = ((diffPairs d).filter (Covered M c i)).card := by
  unfold cnt
  rw [doubleCount (colorClass M c i) (diffPairs d) (fun u e => e ⊆ u), card_filter]
  refine sum_congr rfl fun e he => ?_
  exact card_class_supersets_le hc (mem_diffPairs.mp he).1 i

lemma pair_zero (he : e.card = 2) (h0 : (0 : ZMod p) ∈ e) :
    ∃ a, a ≠ 0 ∧ e = {0, a} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he
  rcases mem_insert.mp h0 with h | h
  · exact ⟨y, fun hy => hxy (h.symm.trans hy.symm), by rw [← h]⟩
  · rw [mem_singleton] at h
    exact ⟨x, fun hx => hxy (hx.trans h), by rw [← h, pair_comm]⟩

/-- Lemma (b)(2), difference part: `N_i` has exactly one pair of each nonzero difference. -/
theorem existsUnique_missedPairs_diff (hM : IsStarter M) (hp : 5 ≤ p) (hc : IsProperColoring M c)
    (i : Fin (p - 3)) {d : ZMod p} (hd : d ≠ 0) :
    ∃! m, m ∈ missedPairs M c i ∧ HasDiff m d := by
  refine existsUnique_of_card_filter ?_
  have hcov := card_filter_add_card_filter_not (s := diffPairs d) (Covered M c i)
  rw [← sum_cnt_eq_card_covered hc, sum_cnt_class hM hp hc i hd, card_diffPairs hp hd] at hcov
  have hA : (diffPairs d).filter (fun e => ¬ Covered M c i e) =
      (M.filter (fun m => HasDiff m d)) ∪ ((missedPairs M c i).filter (fun m => HasDiff m d)) := by
    ext e
    simp only [mem_filter, mem_diffPairs, mem_union]
    constructor
    · rintro ⟨⟨he, hde⟩, hcov⟩
      by_cases heM : e ∈ M
      · exact Or.inl ⟨heM, hde⟩
      · refine Or.inr ⟨mem_missedPairs.mpr ⟨he, ?_, heM, fun u hu hsub => hcov ⟨u, hu, hsub⟩⟩, hde⟩
        intro h0
        obtain ⟨a, ha, rfl⟩ := pair_zero he h0
        exact hcov (covered_zero hM hc ha i)
    · rintro (⟨heM, hde⟩ | ⟨heN, hde⟩)
      · refine ⟨⟨hM.card_eq e heM, hde⟩, ?_⟩
        rintro ⟨u, hu, hsub⟩
        exact (mem_V.mp (mem_colorClass.mp hu).1).2 e heM hsub
      · have h := mem_missedPairs.mp heN
        exact ⟨⟨h.1, hde⟩, fun ⟨u, hu, hsub⟩ => h.2.2.2 u hu hsub⟩
  have hdisj : Disjoint (M.filter (fun m => HasDiff m d))
      ((missedPairs M c i).filter (fun m => HasDiff m d)) :=
    (disjoint_missedPairs_M (c := c) i).mono (filter_subset _ _) (filter_subset _ _)
  have hMd : (M.filter (fun m => HasDiff m d)).card = 1 := by
    obtain ⟨m, hm, hu⟩ := hM.existsUnique_diff d hd
    rw [card_eq_one]
    refine ⟨m, ?_⟩
    ext e
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hu e h, fun h => h ▸ hm⟩
  rw [hA, card_union_of_disjoint hdisj, hMd] at hcov
  omega

lemma pair_inj (hy : y ≠ x) (h : ({x, y} : Finset (ZMod p)) = {x, y'}) :
    y = y' := by
  have : y ∈ ({x, y'} : Finset (ZMod p)) := by rw [← h]; simp
  rcases mem_insert.mp this with h1 | h1
  · exact absurd h1 hy
  · exact mem_singleton.mp h1

/-- Pairs through `x ≠ 0` that are not in `M`. -/
def throughPairs (M : Finset (Finset (ZMod p))) (x : ZMod p) : Finset (Finset (ZMod p)) :=
  (univ.powersetCard 2).filter (fun e => x ∈ e ∧ e ∉ M)

lemma mem_throughPairs : e ∈ throughPairs M x ↔ e.card = 2 ∧ x ∈ e ∧ e ∉ M := by
  simp [throughPairs, mem_powersetCard]

lemma card_throughPairs (hM : IsStarter M) (hx : x ≠ 0) : (throughPairs M x).card = p - 2 := by
  obtain ⟨hm1, hm2⟩ := hM.mate_spec hx
  have hset : throughPairs M x =
      (((univ : Finset (ZMod p)).erase x).erase (hM.mate x)).image
        (fun y => ({x, y} : Finset (ZMod p))) := by
    ext e
    rw [mem_throughPairs, mem_image]
    constructor
    · rintro ⟨he, hxe, heM⟩
      have : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, he]
      obtain ⟨y, hy⟩ := card_eq_one.mp this
      have hye : y ∈ e.erase x := by rw [hy]; simp
      rw [mem_erase] at hye
      have hee : e = {x, y} := pair_eq_of_mem he hxe hye.2 hye.1.symm
      refine ⟨y, ?_, hee.symm⟩
      simp only [mem_erase, mem_univ, and_true]
      refine ⟨fun h => heM ?_, hye.1⟩
      rw [hee, h]; exact hm2
    · rintro ⟨y, hy, rfl⟩
      simp only [mem_erase, mem_univ, and_true] at hy
      refine ⟨card_pair hy.2.symm, by simp, fun hmem => ?_⟩
      have := hM.eq_pair_of_mem hmem (x := x) (by simp)
      have hy' : y ∈ ({x, hM.mate x} : Finset (ZMod p)) := by rw [← this]; simp
      rcases mem_insert.mp hy' with h | h
      · exact hy.2 h
      · exact hy.1 (mem_singleton.mp h)
  rw [hset, card_image_of_injOn, card_erase_of_mem (by simp [hm1]), card_erase_of_mem (by simp),
    card_univ, ZMod.card]
  · omega
  · intro y hy y' hy' h
    simp only [mem_coe, mem_erase, mem_univ, and_true] at hy hy'
    exact pair_inj (x := x) hy.2 h

lemma card_class_supersets_eq_one (hc : IsProperColoring M c) (he : e.card = 2) {i : Fin (p - 3)}
    (h : Covered M c i e) : ((colorClass M c i).filter (fun u => e ⊆ u)).card = 1 := by
  rw [card_class_supersets_le hc he]; simp [h]

/-- Parity: `N_i` has an odd number of pairs through each nonzero point. -/
lemma card_missed_through_odd (hM : IsStarter M) (hc : IsProperColoring M c)
    (i : Fin (p - 3)) (hx : x ≠ 0) :
    ∃ k, ((missedPairs M c i).filter (fun e => x ∈ e)).card + 2 * k = p - 2 := by
  classical
  set T := colorClass M c i with hT
  set Q := throughPairs M x with hQ
  set Cx := Q.filter (Covered M c i) with hCx
  set Tx := T.filter (fun u => x ∈ u) with hTx
  have hQc : Q.card = p - 2 := card_throughPairs hM hx
  have hNx : (missedPairs M c i).filter (fun e => x ∈ e) = Q.filter (fun e => ¬ Covered M c i e) := by
    ext e
    simp only [mem_filter, mem_missedPairs, hQ, mem_throughPairs]
    constructor
    · rintro ⟨⟨he, -, heM, hcov⟩, hxe⟩
      exact ⟨⟨he, hxe, heM⟩, fun ⟨u, hu, hsub⟩ => hcov u hu hsub⟩
    · rintro ⟨⟨he, hxe, heM⟩, hcov⟩
      refine ⟨⟨he, ?_, heM, fun u hu hsub => hcov ⟨u, hu, hsub⟩⟩, hxe⟩
      intro h0
      obtain ⟨a, ha, rfl⟩ := pair_zero he h0
      exact hcov (covered_zero hM hc ha i)
  have hsum : Cx.card + (Q.filter (fun e => ¬ Covered M c i e)).card = Q.card :=
    card_filter_add_card_filter_not (s := Q) (Covered M c i)
  have hCx2 : Cx.card = 2 * Tx.card := by
    have hdc := doubleCount Tx Cx (fun u e => e ⊆ u)
    have hR : ∑ e ∈ Cx, (Tx.filter (fun u => e ⊆ u)).card = Cx.card := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun e he => ?_
      rw [hCx, mem_filter, hQ, mem_throughPairs] at he
      have : Tx.filter (fun u => e ⊆ u) = T.filter (fun u => e ⊆ u) := by
        ext u
        simp only [hTx, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 he.1.2.1⟩, h.2⟩⟩
      rw [this]
      exact card_class_supersets_eq_one hc he.1.1 he.2
    have hL : ∀ u ∈ Tx, (Cx.filter (· ⊆ u)).card = 2 := by
      intro u hu
      rw [hTx, mem_filter, hT, mem_colorClass] at hu
      have hu3 := (mem_V.mp hu.1.1).1
      have himg : Cx.filter (· ⊆ u) = (u.erase x).image (fun y => ({x, y} : Finset (ZMod p))) := by
        ext e
        simp only [hCx, hQ, mem_filter, mem_throughPairs, mem_image, mem_erase]
        constructor
        · rintro ⟨⟨⟨he, hxe, -⟩, -⟩, heu⟩
          have : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, he]
          obtain ⟨y, hy⟩ := card_eq_one.mp this
          have hye : y ∈ e.erase x := by rw [hy]; simp
          rw [mem_erase] at hye
          exact ⟨y, ⟨hye.1, heu hye.2⟩, (pair_eq_of_mem he hxe hye.2 hye.1.symm).symm⟩
        · rintro ⟨y, ⟨hyx, hyu⟩, rfl⟩
          have hsub : ({x, y} : Finset (ZMod p)) ⊆ u := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact hu.2
            · rw [mem_singleton.mp hz]; exact hyu
          refine ⟨⟨⟨card_pair hyx.symm, by simp, fun hmem => ?_⟩, ⟨u, ?_, hsub⟩⟩, hsub⟩
          · exact (mem_V.mp hu.1.1).2 _ hmem hsub
          · exact mem_colorClass.mpr ⟨hu.1.1, hu.1.2⟩
      rw [himg, card_image_of_injOn, card_erase_of_mem hu.2, hu3]
      intro y hy y' hy' h
      simp only [mem_coe, mem_erase] at hy hy'
      exact pair_inj (x := x) hy.1 h
    rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm] at hdc
    rw [← hR, ← hdc]
  rw [hNx]
  exact ⟨Tx.card, by omega⟩

lemma card_filter_eq_one_of_existsUnique {α : Type*} {S : Finset α} {P : α → Prop}
    [DecidablePred P] (h : ∃! m, m ∈ S ∧ P m) : (S.filter P).card = 1 := by
  obtain ⟨m, hm, hu⟩ := h
  rw [card_eq_one]
  refine ⟨m, ?_⟩
  ext y
  simp only [mem_filter, mem_singleton]
  exact ⟨fun hy => hu y hy, fun hy => hy ▸ hm⟩

lemma card_nonzero_diffs (hp : 5 ≤ p) (he : e.card = 2) :
    ((univ.erase (0 : ZMod p)).filter (fun d => HasDiff e d)).card = 2 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
  have h2 := two_ne_zero_zmod hp (p := p)
  have hne : b - a ≠ a - b := by
    intro h
    have : (2 : ZMod p) * (b - a) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · exact hab (sub_eq_zero.mp h').symm
  have : (univ.erase (0 : ZMod p)).filter (fun d => HasDiff ({a, b} : Finset (ZMod p)) d) =
      {b - a, a - b} := by
    ext d
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton, HasDiff]
    constructor
    · rintro ⟨hd, a', ha', b', hb', h⟩
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd (by rw [← h, sub_self]) hd
      · left; exact h.symm
      · right; exact h.symm
      · exact absurd (by rw [← h, sub_self]) hd
    · rintro (rfl | rfl)
      · exact ⟨sub_ne_zero.mpr hab.symm, a, Or.inl rfl, b, Or.inr rfl, rfl⟩
      · exact ⟨sub_ne_zero.mpr hab, b, Or.inr rfl, a, Or.inl rfl, rfl⟩
  rw [this, card_pair hne]

lemma sum_card_missed_diff (hM : IsStarter M) (hp : 5 ≤ p) (hc : IsProperColoring M c)
    (i : Fin (p - 3)) : 2 * (missedPairs M c i).card = p - 1 := by
  have h1 : ∑ d ∈ (univ : Finset (ZMod p)).erase 0,
      ((missedPairs M c i).filter (fun e => HasDiff e d)).card = p - 1 := by
    rw [sum_congr rfl (g := fun _ => 1), sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    intro d hd
    exact card_filter_eq_one_of_existsUnique
      (existsUnique_missedPairs_diff hM hp hc i (mem_erase.mp hd).1)
  have h2 := doubleCount ((univ : Finset (ZMod p)).erase 0) (missedPairs M c i)
    (fun d e => HasDiff e d)
  rw [h1, sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul] at h2
  · omega
  · intro e he
    exact card_nonzero_diffs hp (mem_missedPairs.mp he).1

/-- Lemma (b)(2): `N_i` is a starter. -/
theorem isStarter_missedPairs (hM : IsStarter M) (hp : 5 ≤ p) (hc : IsProperColoring M c)
    (i : Fin (p - 3)) : IsStarter (missedPairs M c i) := by
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  have hcount : ∀ x ∈ (univ : Finset (ZMod p)).erase 0,
      ((missedPairs M c i).filter (fun e => x ∈ e)).card = 1 := by
    have hge : ∀ x ∈ (univ : Finset (ZMod p)).erase 0,
        1 ≤ ((missedPairs M c i).filter (fun e => x ∈ e)).card := by
      intro x hx
      obtain ⟨k, hk⟩ := card_missed_through_odd hM hc i (mem_erase.mp hx).1
      omega
    have hsum : ∑ x ∈ (univ : Finset (ZMod p)).erase 0,
        ((missedPairs M c i).filter (fun e => x ∈ e)).card = 2 * (missedPairs M c i).card := by
      rw [doubleCount ((univ : Finset (ZMod p)).erase 0) (missedPairs M c i) (fun x e => x ∈ e)]
      rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
      intro e he
      have h := mem_missedPairs.mp he
      have : ((univ : Finset (ZMod p)).erase 0).filter (fun x => x ∈ e) = e := by
        ext z
        simp only [mem_filter, mem_erase, mem_univ, and_true]
        exact ⟨fun h => h.2, fun hz => ⟨fun h0 => h.2.1 (h0 ▸ hz), hz⟩⟩
      rw [this, h.1]
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0, hne⟩ := hcon
    have hlt : ∑ _x ∈ (univ : Finset (ZMod p)).erase 0, 1 <
        ∑ x ∈ (univ : Finset (ZMod p)).erase 0,
          ((missedPairs M c i).filter (fun e => x ∈ e)).card :=
      sum_lt_sum hge ⟨x0, hx0, by have := hge x0 hx0; omega⟩
    rw [hsum, sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card, sum_card_missed_diff hM hp hc i] at hlt
    exact lt_irrefl _ hlt
  refine ⟨fun m hm => (mem_missedPairs.mp hm).1, fun m hm => (mem_missedPairs.mp hm).2.1,
    fun x hx => ?_, fun d hd => existsUnique_missedPairs_diff hM hp hc i hd⟩
  exact existsUnique_of_card_filter (hcount x (mem_erase.mpr ⟨hx, mem_univ _⟩))

end Coloring

section Symmetric

variable {M : Finset (Finset (ZMod p))}

/-- The starter `M* = {{x, -x} : x ≠ 0}`. -/
def starPairs (p : ℕ) [Fact p.Prime] : Finset (Finset (ZMod p)) :=
  (univ.erase 0).image (fun x => ({x, -x} : Finset (ZMod p)))

/-- A pair of a starter closed under negation has the form `{a, -a}`. -/
lemma IsStarter.exists_neg_of_mem (hM : IsStarter M) (hp : 5 ≤ p)
    (hneg : ∀ m ∈ M, m.image (fun z => -z) ∈ M) {m : Finset (ZMod p)} (hm : m ∈ M) :
    ∃ a, a ≠ 0 ∧ m = {a, -a} := by
  have h2 := two_ne_zero_zmod hp (p := p)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hM.card_eq m hm)
  have ha : a ≠ 0 := hM.ne_zero_of_mem hm (by simp)
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨m0, -, hu⟩ := hM.existsUnique_diff (b - a) hd
  have h1 := hu {a, b} ⟨hm, a, by simp, b, by simp, rfl⟩
  have h3 := hu _ ⟨hneg _ hm, -b, by simp, -a, by simp, by ring⟩
  have heq : ({a, b} : Finset (ZMod p)).image (fun z => -z) = {a, b} := h3.trans h1.symm
  have hmem : -a ∈ ({a, b} : Finset (ZMod p)) := by
    rw [← heq]; exact mem_image.mpr ⟨a, by simp, rfl⟩
  rcases mem_insert.mp hmem with h | h
  · exfalso
    have : (2 : ZMod p) * a = 0 := by linear_combination -h
    exact ha ((mul_eq_zero.mp this).resolve_left h2)
  · rw [mem_singleton] at h
    exact ⟨a, ha, by rw [h]⟩

/-- A starter closed under negation is `M* = {{x, -x} : x ≠ 0}`. -/
theorem eq_starPairs_of_neg (hM : IsStarter M) (hp : 5 ≤ p)
    (hneg : ∀ m ∈ M, m.image (fun z => -z) ∈ M) : M = starPairs p := by
  ext m
  rw [starPairs, mem_image]
  constructor
  · intro hm
    obtain ⟨a, ha, rfl⟩ := hM.exists_neg_of_mem hp hneg hm
    exact ⟨a, mem_erase.mpr ⟨ha, mem_univ _⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 := (mem_erase.mp hx).1
    obtain ⟨m, ⟨hmM, hxm⟩, -⟩ := hM.existsUnique_mem x hx0
    obtain ⟨a, ha, rfl⟩ := hM.exists_neg_of_mem hp hneg hmM
    rcases mem_insert.mp hxm with h | h
    · rw [h]; exact hmM
    · rw [mem_singleton] at h
      rw [h, neg_neg, pair_comm]; exact hmM

end Symmetric

end StarGraph

end Erdos835
