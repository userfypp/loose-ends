module

public import problems.erdos_0835.lean.fixed_bound
public import problems.erdos_0835.lean.pair_count
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Erdős #835: the types of symmetries of prime order (Theorem 6.1)

Let `g` be a symmetry of prime order `q` of a coloring with property `P(k)`, with `m` cycles of
length `q` and `e` fixed points on the points, and `f` fixed colors. Theorem 6.1 of the notes gives
necessary conditions on `(q, m, e, f)`. This file proves them and packs them in a decidable
predicate `Admissible k q m e f`, so that the tables of Corollary 6.2 (k = 16) and Section 11
(k = 18) follow by kernel computation.

* `card_moved_eq`: an invariant set has `q` times as many moved points as `g`-orbits of moved
  points.
* `invariant_supersets_le`: an upper bound for the number of invariant `k`-sets containing an
  invariant set `T`, in terms of the numbers of cycles and of fixed points outside `T`.
* `prime_symmetry_admissible`: the type of a symmetry `g ≠ 1` of prime order is admissible.
* `prime_types_k16`, `prime_types_k18`: the tables.
-/

@[expose] public section

namespace Erdos835

open Finset

section Orbits

variable {α : Type*} [DecidableEq α] {g : Equiv.Perm α} {q : ℕ}

lemma mem_orbitSet_self (hq : q.Prime) (x : α) : x ∈ orbitSet g q x :=
  Finset.mem_image.2 ⟨0, Finset.mem_range.2 hq.pos, by simp⟩

omit [DecidableEq α] in
lemma pow_apply_moved {x : α} (hx : g x ≠ x) (j : ℕ) : g ((g ^ j) x) ≠ (g ^ j) x := by
  intro h
  apply hx
  apply (g ^ j).injective
  rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, h]

lemma orbitSet_moved {x y : α} (hx : g x ≠ x) (hy : y ∈ orbitSet g q x) : g y ≠ y := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
  exact pow_apply_moved hx j

lemma orbitSet_eq_of_mem (hq : q.Prime) (hg : g ^ q = 1) {x y : α} (hx : g x ≠ x)
    (hy : y ∈ orbitSet g q x) : orbitSet g q y = orbitSet g q x :=
  Finset.eq_of_subset_of_card_le (orbitSet_subset (orbitSet_invariant hq hg x) hy)
    (by rw [card_orbitSet hq hg hx, card_orbitSet hq hg (orbitSet_moved hx hy)])

/-- The `g`-orbits of the moved points of `X`. -/
def orbsOf (g : Equiv.Perm α) (q : ℕ) (X : Finset α) : Finset (Finset α) :=
  (X.filter (fun x => g x ≠ x)).image (orbitSet g q)

lemma orbsOf_mono {X Y : Finset α} (h : X ⊆ Y) : orbsOf g q X ⊆ orbsOf g q Y :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

lemma biUnion_orbsOf (hq : q.Prime) {X : Finset α} (hX : X.map g.toEmbedding = X) :
    (orbsOf g q X).biUnion id = X.filter (fun x => g x ≠ x) := by
  ext y
  simp only [Finset.mem_biUnion, orbsOf, Finset.mem_image, Finset.mem_filter, id]
  constructor
  · rintro ⟨O, ⟨x, ⟨hxX, hx⟩, rfl⟩, hy⟩
    exact ⟨orbitSet_subset hX hxX hy, orbitSet_moved hx hy⟩
  · rintro ⟨hyX, hy⟩
    exact ⟨_, ⟨y, ⟨hyX, hy⟩, rfl⟩, mem_orbitSet_self hq y⟩

lemma card_orbsOf_mem (hq : q.Prime) (hg : g ^ q = 1) {X : Finset α} {O : Finset α}
    (hO : O ∈ orbsOf g q X) : O.card = q := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hO
  exact card_orbitSet hq hg (Finset.mem_filter.1 hx).2

/-- An invariant set has `q` times as many moved points as orbits of moved points. -/
theorem card_moved_eq (hq : q.Prime) (hg : g ^ q = 1) {X : Finset α}
    (hX : X.map g.toEmbedding = X) :
    (X.filter (fun x => g x ≠ x)).card = q * (orbsOf g q X).card := by
  rw [← biUnion_orbsOf hq hX, Finset.card_biUnion, Finset.sum_congr rfl
    (fun O hO => (card_orbsOf_mem (X := X) hq hg hO : (id O).card = q)), Finset.sum_const,
    smul_eq_mul, mul_comm]
  intro O hO O' hO' hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hO
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hO'
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz hz'
  apply hne
  rw [← orbitSet_eq_of_mem hq hg (Finset.mem_filter.1 hx).2 hz,
    orbitSet_eq_of_mem hq hg (Finset.mem_filter.1 hy).2 hz']

/-- An invariant set is determined by its fixed points and its orbits. -/
lemma eq_of_orbsOf (hq : q.Prime) {X Y : Finset α} (hX : X.map g.toEmbedding = X)
    (hY : Y.map g.toEmbedding = Y) (hf : X.filter (fun x => g x = x) = Y.filter (fun x => g x = x))
    (ho : orbsOf g q X = orbsOf g q Y) : X = Y := by
  rw [← Finset.filter_union_filter_not_eq (p := fun x => g x = x) X,
    ← Finset.filter_union_filter_not_eq (p := fun x => g x = x) Y, hf, ← biUnion_orbsOf hq hX,
    ← biUnion_orbsOf hq hY, ho]

end Orbits

section Count

variable {α : Type*} [Fintype α] [DecidableEq α] {g : Equiv.Perm α} {q : ℕ}

omit [Fintype α] in
/-- Numerical facts for an invariant `k`-set `X` containing an invariant set `T`. -/
lemma superset_numbers (hq : q.Prime) (hg : g ^ q = 1) {T X : Finset α}
    (hT : T.map g.toEmbedding = T) (hX : X.map g.toEmbedding = X) (hTX : T ⊆ X) :
    (X.filter (fun x => g x = x) \ T).card + q * (orbsOf g q X \ orbsOf g q T).card =
      X.card - T.card ∧ T.card ≤ X.card := by
  have c1 := card_moved_eq hq hg hX
  have c2 := card_moved_eq hq hg hT
  have s1 : (X.filter (fun x => g x = x)).card + (X.filter (fun x => g x ≠ x)).card = X.card :=
    Finset.card_filter_add_card_filter_not _
  have s2 : (T.filter (fun x => g x = x)).card + (T.filter (fun x => g x ≠ x)).card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have ho : orbsOf g q T ⊆ orbsOf g q X := orbsOf_mono hTX
  have hf : T.filter (fun x => g x = x) ⊆ X.filter (fun x => g x = x) :=
    Finset.filter_subset_filter _ hTX
  have e1 : X.filter (fun x => g x = x) \ T =
      X.filter (fun x => g x = x) \ T.filter (fun x => g x = x) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [e1, Finset.card_sdiff_of_subset hf, Finset.card_sdiff_of_subset ho]
  have hle := Finset.card_le_card ho
  have hle2 := Finset.card_le_card hf
  have hm : q * ((orbsOf g q X).card - (orbsOf g q T).card) + q * (orbsOf g q T).card =
      q * (orbsOf g q X).card := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

/-- Upper bound for the number of invariant `k`-sets containing an invariant set `T`: such a
set is `T` plus `j` orbits outside `T` plus `k - |T| - q j` fixed points outside `T`. -/
theorem invariant_supersets_le (hq : q.Prime) (hg : g ^ q = 1) {T : Finset α}
    (hT : T.map g.toEmbedding = T) (k : ℕ) :
    (Finset.univ.filter (fun X : Finset α =>
      X.card = k ∧ T ⊆ X ∧ X.map g.toEmbedding = X)).card ≤
    ∑ j ∈ Finset.range ((orbsOf g q Finset.univ \ orbsOf g q T).card + 1),
      (orbsOf g q Finset.univ \ orbsOf g q T).card.choose j *
        (if q * j ≤ k - T.card then
          ((Finset.univ.filter (fun x => g x = x)) \ T).card.choose (k - T.card - q * j)
        else 0) := by
  set A := orbsOf g q Finset.univ \ orbsOf g q T with hA
  set B := (Finset.univ.filter (fun x => g x = x)) \ T with hB
  set 𝒳 := Finset.univ.filter (fun X : Finset α =>
      X.card = k ∧ T ⊆ X ∧ X.map g.toEmbedding = X) with h𝒳
  set h : ℕ → ℕ := fun j => if q * j ≤ k - T.card then B.card.choose (k - T.card - q * j) else 0
    with hh
  have hmem : ∀ X ∈ 𝒳, X.card = k ∧ T ⊆ X ∧ X.map g.toEmbedding = X := fun X hX =>
    (Finset.mem_filter.1 hX).2
  have hmaps : (𝒳 : Set (Finset α)).MapsTo (fun X => orbsOf g q X \ orbsOf g q T) A.powerset := by
    intro X _
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    exact Finset.sdiff_subset_sdiff (orbsOf_mono (Finset.subset_univ X)) le_rfl
  calc 𝒳.card = ∑ Y ∈ A.powerset, (𝒳.filter (fun X => orbsOf g q X \ orbsOf g q T = Y)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ Y ∈ A.powerset, h Y.card := by
        refine Finset.sum_le_sum (fun Y _ => ?_)
        by_cases hY : q * Y.card ≤ k - T.card
        · have hhY : h Y.card = B.card.choose (k - T.card - q * Y.card) := by
            simp only [hh, hY, ite_true]
          rw [hhY, ← Finset.card_powersetCard]
          refine Finset.card_le_card_of_injOn (fun X => X.filter (fun x => g x = x) \ T) ?_ ?_
          · intro X hX
            obtain ⟨hX1, hφ⟩ := Finset.mem_filter.1 hX
            obtain ⟨hXc, hTX, hXi⟩ := hmem X hX1
            have := superset_numbers hq hg hT hXi hTX
            rw [Finset.mem_coe, Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨hx.1.2, hx.2⟩
            · rw [hφ] at this
              beta_reduce
              omega
          · intro X hX X' hX' heq
            obtain ⟨hX1, hφ⟩ := Finset.mem_filter.1 hX
            obtain ⟨hX1', hφ'⟩ := Finset.mem_filter.1 hX'
            obtain ⟨_, hTX, hXi⟩ := hmem X hX1
            obtain ⟨_, hTX', hXi'⟩ := hmem X' hX1'
            simp only at heq
            refine eq_of_orbsOf hq hXi hXi' ?_ ?_
            · rw [← Finset.sdiff_union_of_subset (Finset.filter_subset_filter
                (fun x => g x = x) hTX), ← Finset.sdiff_union_of_subset (Finset.filter_subset_filter
                (fun x => g x = x) hTX')]
              have e : ∀ Z : Finset α, Z.filter (fun x => g x = x) \ T.filter (fun x => g x = x) =
                  Z.filter (fun x => g x = x) \ T := by
                intro Z; ext x; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
              rw [e, e, heq]
            · rw [← Finset.sdiff_union_of_subset (orbsOf_mono (g := g) (q := q) hTX),
                ← Finset.sdiff_union_of_subset (orbsOf_mono (g := g) (q := q) hTX'), hφ, hφ']
        · have hhY : h Y.card = 0 := by simp only [hh, hY, ite_false]
          rw [hhY, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro X hX hφ
          obtain ⟨hXc, hTX, hXi⟩ := hmem X hX
          have := superset_numbers hq hg hT hXi hTX
          rw [hφ] at this
          omega
    _ = _ := by
        rw [Finset.sum_powerset_apply_card]
        simp only [smul_eq_mul, hh]

end Count

section Admissible

/-- `Nat.choose` through factorials, for fast kernel evaluation. -/
def fch (n r : ℕ) : ℕ := n.descFactorial r / r.factorial

lemma fch_eq (n r : ℕ) : fch n r = n.choose r := (Nat.choose_eq_descFactorial_div_factorial n r).symm

/-- The upper bound of `invariant_supersets_le` for `T` made of `jt` cycles and `t` fixed points. -/
def invBound (k q m e jt t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m - jt + 1), fch (m - jt) j *
    (if q * j ≤ k - (jt * q + t) then fch (e - t) (k - (jt * q + t) - q * j) else 0)

/-- Theorem 6.1 as a decidable condition on a type: `m` cycles of length `q` and `e` fixed points on
the points, `f` fixed colors. -/
def Admissible (k q m e f : ℕ) : Bool :=
  -- `f ≡ k + 1 (mod q)`
  (decide (f ≤ k + 1) && (k + 1 - f) % q == 0) &&
  -- (1): an invariant `(k+1)`-set of `j` cycles has `f` fixed points
  (List.range (m + 1)).all (fun j =>
    !(decide (j * q ≤ k + 1) && decide (k + 1 - j * q ≤ e)) || (k + 1 - j * q == f)) &&
  -- (2): Proposition 2
  (!(f == k + 1) || (e == 0 && k % q == 0 && (k / q + 1) % q == 0)) &&
  -- no fixed color: no invariant `k`-set
  (!(f == 0) || (List.range (m + 1)).all (fun j =>
    !(decide (j * q ≤ k) && decide (k - j * q ≤ e)))) &&
  -- (3): the invariant blocks of the fixed colors through `T`
  (List.range (m + 1)).all (fun jt => (List.range (e + 1)).all (fun t =>
    !(decide (jt * q + t + 1 ≤ k)) ||
      decide (f * (fch (2 * k - (jt * q + t)) (k - 1 - (jt * q + t)) / (k - (jt * q + t)) % q)
        ≤ invBound k q m e jt t)))

end Admissible

section Theorem

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {col : Finset α → κ} {k : ℕ} {g : Equiv.Perm α} {γ : κ → κ} {q : ℕ}

omit [Fintype α] [DecidableEq α] in
lemma map_fixed {Z : Finset α} (hZ : ∀ x ∈ Z, g x = x) : Z.map g.toEmbedding = Z := by
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [hZ x hx]; exact hx
  · intro hy; exact ⟨y, hy, hZ y hy⟩

lemma filter_moved_univ : (Finset.univ.filter (fun x => g x ≠ x)) = g.support := by
  ext x; simp [Equiv.Perm.mem_support]

lemma card_fixed_add_support :
    (Finset.univ.filter (fun x => g x = x)).card + g.support.card = Fintype.card α := by
  rw [← filter_moved_univ, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- An invariant set of `j` cycles and `t` fixed points. -/
lemma exists_invariant_type (hq : q.Prime) (hg : g ^ q = 1) {j t : ℕ}
    (hj : j * q ≤ g.support.card) (ht : t ≤ (Finset.univ.filter (fun x => g x = x)).card) :
    ∃ T : Finset α, T.map g.toEmbedding = T ∧ T.card = j * q + t ∧
      (T.filter (fun x => g x = x)).card = t ∧ (orbsOf g q T).card = j ∧
      ((Finset.univ.filter (fun x => g x = x)) \ T).card =
        (Finset.univ.filter (fun x => g x = x)).card - t := by
  obtain ⟨I, hI, hImov, hIc⟩ := exists_invariant_cycles hq hg hj
  obtain ⟨Z, hZsub, hZc⟩ := Finset.exists_subset_card_eq ht
  have hZfix : ∀ x ∈ Z, g x = x := fun x hx => (Finset.mem_filter.1 (hZsub hx)).2
  have hdisj : Disjoint I Z := Finset.disjoint_left.2 fun x hxI hxZ => hImov x hxI (hZfix x hxZ)
  have hTinv : (I ∪ Z).map g.toEmbedding = I ∪ Z := by
    rw [Finset.map_union, hI, map_fixed hZfix]
  have hTf : (I ∪ Z).filter (fun x => g x = x) = Z := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hfx⟩
      · exact absurd hfx (hImov x hx)
      · exact hx
    · intro hx; exact ⟨Or.inr hx, hZfix x hx⟩
  have hTm : (I ∪ Z).filter (fun x => g x ≠ x) = I := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hfx⟩
      · exact hx
      · exact absurd (hZfix x hx) hfx
    · intro hx; exact ⟨Or.inl hx, hImov x hx⟩
  refine ⟨I ∪ Z, hTinv, by rw [Finset.card_union_of_disjoint hdisj, hIc, hZc], by rw [hTf, hZc],
    ?_, ?_⟩
  · have h := card_moved_eq hq hg hTinv
    rw [hTm, hIc, mul_comm] at h
    exact (Nat.eq_of_mul_eq_mul_left hq.pos h).symm
  · have e : (Finset.univ.filter (fun x => g x = x)) \ (I ∪ Z) =
        (Finset.univ.filter (fun x => g x = x)) \ Z := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, not_or]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, fun hx => hImov x hx h1, h3⟩
    rw [e, Finset.card_sdiff_of_subset hZsub, hZc]

/-- **Theorem 6.1.** The type of a symmetry `g ≠ 1` of prime order `q` is admissible. -/
theorem prime_symmetry_admissible (hα : Fintype.card α = 2 * k)
    (hκ : Fintype.card κ = k + 1) (hk : 2 ≤ k) (hinj : ExtInj col k) (hsym : IsSymm col k g γ)
    (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    Admissible k q (g.support.card / q) (Finset.univ.filter (fun x => g x = x)).card
      (Finset.univ.filter (fun i => γ i = i)).card = true := by
  have hqF : Fact q.Prime := ⟨hq⟩
  obtain ⟨M, hM⟩ := card_support_eq_mul hq hg
  have hMd : g.support.card / q = M := by rw [hM, Nat.mul_div_cancel _ hq.pos]
  rw [hMd]
  set E := (Finset.univ.filter (fun x => g x = x)).card with hE
  set F := (Finset.univ.filter (fun i => γ i = i)).card with hF
  have hEM : E + M * q = 2 * k := by rw [← hM, hE, card_fixed_add_support, hα]
  have hFk : F ≤ k + 1 := hκ ▸ Finset.card_filter_le _ _
  -- an invariant set of `j` cycles and `t` fixed points
  have hT : ∀ j t, j ≤ M → t ≤ E → ∃ T : Finset α, T.map g.toEmbedding = T ∧
      T.card = j * q + t ∧ (T.filter (fun x => g x = x)).card = t ∧ (orbsOf g q T).card = j ∧
      ((Finset.univ.filter (fun x => g x = x)) \ T).card = E - t := fun j t hj ht =>
    exists_invariant_type hq hg (by rw [hM]; exact Nat.mul_le_mul_right q hj) ht
  -- `γ^[q] = id`
  have hγq : γ^[q] = id := by
    funext i
    obtain ⟨W, hW⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
      (n := k - 1) (by rw [Finset.card_univ, hα]; omega)
    obtain ⟨y, hyW, hyi⟩ := ext_surj hα hκ hinj (W := W) (by omega) i
    have h := isSymm_pow hsym q (insert y W) (by rw [Finset.card_insert_of_notMem hyW]; omega)
    rw [hg, hyi] at h
    rw [id, ← h, ← hyi]
    congr 1
    ext x; simp [Equiv.Perm.one_def]
  -- invariant `k`-sets have fixed colors
  have hinvcol : ∀ A : Finset α, A.card = k → A.map g.toEmbedding = A → γ (col A) = col A := by
    intro A hA hAi
    rw [← hsym A hA, hAi]
  unfold Admissible
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp, decide_eq_true_eq,
    beq_iff_eq, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨hFk, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `F ≡ k + 1 (mod q)`
    have h := card_modEq_filter_fixed γ hγq Finset.univ (fun i _ => Finset.mem_univ _)
    rw [Finset.card_univ, hκ] at h
    exact Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hFk).1 h.symm)
  · -- (1)
    intro j hj
    by_cases hc : j * q ≤ k + 1 ∧ k + 1 - j * q ≤ E
    · right
      obtain ⟨K, hK, hKc, hKf, -, -⟩ := hT j (k + 1 - j * q) (by omega) hc.2
      have := fixedColors_card_del hκ (by omega) hinj hsym hK (by rw [hKc]; omega)
      rw [hKf] at this
      exact this.symm
    · left
      intro h1
      exact fun h2 => hc ⟨h1, h2⟩
  · -- (2)
    by_cases hFk1 : F = k + 1
    swap
    · left; simpa using hFk1
    right
    have hall : ∀ i, γ i = i := by
      have : Finset.univ.filter (fun i => γ i = i) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_univ, hκ, ← hF, hFk1])
      intro i
      have hi : i ∈ Finset.univ.filter (fun i => γ i = i) := by rw [this]; exact Finset.mem_univ i
      exact (Finset.mem_filter.1 hi).2
    have hfix : ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = col A := by
      intro A hA; rw [hsym A hA, hall]
    obtain ⟨hmov, hqk, hqk2⟩ := color_fixing_prime hα hκ hk hinj hfix hq hg hg1
    refine ⟨⟨?_, Nat.mod_eq_zero_of_dvd hqk⟩, Nat.mod_eq_zero_of_dvd hqk2⟩
    rw [hE, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ => hmov x
  · -- no fixed color
    by_cases hF0 : F = 0
    swap
    · left; simpa using hF0
    right
    intro j hj hjk hjE
    obtain ⟨A, hA, hAc, -, -, -⟩ := hT j (k - j * q) (by omega) hjE
    have hAk : A.card = k := by rw [hAc]; omega
    have hmem : col A ∈ Finset.univ.filter (fun i => γ i = i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hinvcol A hAk hA⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [← hF] at hpos
    omega
  · -- (3)
    intro jt hjt t ht
    by_cases hs : jt * q + t + 1 ≤ k
    · right
      obtain ⟨T, hTi, hTc, hTf, hTo, hTB⟩ := hT jt t (by omega) (by omega)
      set n := k - (jt * q + t) with hn
      -- each fixed color has at least `L % q` invariant blocks through `T`
      have hlow : ∀ i ∈ Finset.univ.filter (fun i => γ i = i),
          fch (2 * k - (jt * q + t)) (k - 1 - (jt * q + t)) / (k - (jt * q + t)) % q ≤
            ((Finset.univ.filter (fun X : Finset α =>
              X.card = k ∧ T ⊆ X ∧ X.map g.toEmbedding = X)).filter (fun X => col X = i)).card := by
        intro i hi
        obtain ⟨L, hL, hmod⟩ := invariant_blocks_modEq hα hκ hinj hsym hg
          (Finset.mem_filter.1 hi).2 hTi (by rw [hTc]; exact hs)
        rw [hTc] at hL
        have hLd : fch (2 * k - (jt * q + t)) (k - 1 - (jt * q + t)) / (k - (jt * q + t)) = L := by
          rw [fch_eq, ← hL, Nat.mul_div_cancel _ (by omega)]
        rw [hLd]
        have e : (Finset.univ.filter (fun B : Finset α =>
            (B.card = k ∧ col B = i ∧ T ⊆ B) ∧ B.map g.toEmbedding = B)) =
            (Finset.univ.filter (fun X : Finset α =>
              X.card = k ∧ T ⊆ X ∧ X.map g.toEmbedding = X)).filter (fun X => col X = i) := by
          ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [e] at hmod
        rw [← hmod]
        exact Nat.mod_le _ _
      have hsum := Finset.sum_le_sum hlow
      rw [Finset.sum_const, smul_eq_mul, ← hF] at hsum
      refine hsum.trans ?_
      refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
      rw [← Finset.card_eq_sum_card_fiberwise (fun X _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      refine (invariant_supersets_le hq hg hTi k).trans (le_of_eq ?_)
      have hA : (orbsOf g q Finset.univ \ orbsOf g q T).card = M - jt := by
        have hu := card_moved_eq hq hg (X := (Finset.univ : Finset α)) (by simp)
        rw [filter_moved_univ, hM, mul_comm] at hu
        have hU : (orbsOf g q Finset.univ).card = M := (Nat.eq_of_mul_eq_mul_left hq.pos hu).symm
        rw [Finset.card_sdiff_of_subset (orbsOf_mono (Finset.subset_univ T)), hU, hTo]
      rw [hA, hTB, hTc, invBound]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [fch_eq]
    · left
      exact hs

end Theorem

section Tables

/-- The admissible types at `k = 16` (Corollary 6.2). -/
def types16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 15, 2, 1), (2, 16, 0, 1), (2, 16, 0, 3), (2, 16, 0, 5), (2, 16, 0, 7), (2, 16, 0, 9),
   (3, 10, 2, 2), (5, 6, 2, 2), (7, 4, 4, 3), (17, 1, 15, 0)]

/-- Every admissible type of prime order `q ≤ k + 1` at `k` is in the list `L`. -/
def tableCheck (k : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  ((List.range (k + 2)).filter Nat.Prime).all fun q => (List.range (2 * k + 1)).all fun m =>
    (List.range (k + 2)).all fun f =>
      !(decide (1 ≤ m) && decide (m * q ≤ 2 * k) && Admissible k q m (2 * k - m * q) f) ||
        L.contains (q, m, 2 * k - m * q, f)

lemma mem_of_tableCheck {k : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} (h : tableCheck k L = true)
    {q m f : ℕ} (hq : q.Prime) (hqk : q ≤ k + 1) (hm : 1 ≤ m) (hmq : m * q ≤ 2 * k)
    (hf : f ≤ k + 1) (hadm : Admissible k q m (2 * k - m * q) f = true) :
    (q, m, 2 * k - m * q, f) ∈ L := by
  unfold tableCheck at h
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, List.contains_iff_mem] at h
  have hm2 : m < 2 * k + 1 := by
    have : m ≤ m * q := Nat.le_mul_of_pos_right m hq.pos
    omega
  rcases h q ⟨by omega, by simpa using hq⟩ m hm2 f (by omega) with h | h
  · rcases h with (h | h) | h
    · exact absurd hm h
    · exact absurd hmq h
    · rw [hadm] at h; exact absurd h (by decide)
  · exact h

theorem tableCheck_k16 : tableCheck 16 types16 = true := by decide +kernel

/-- The admissible types at `k = 18` (Section 11). -/
def types18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 17, 2, 1)] ++ (List.range 10).map (fun a => (2, 18, 0, 2 * a + 1)) ++
  [(3, 11, 3, 1), (3, 12, 0, 1), (3, 12, 0, 4), (3, 12, 0, 7), (5, 6, 6, 4), (5, 7, 1, 4),
   (5, 7, 1, 9), (5, 7, 1, 14), (7, 5, 1, 5), (7, 5, 1, 12), (11, 3, 3, 8), (17, 2, 2, 2),
   (19, 1, 17, 0)]

theorem tableCheck_k18 : tableCheck 18 types18 = true := by decide +kernel

/-- A symmetry `g ≠ 1` of prime order has a type in any list that passes `tableCheck`. -/
theorem prime_type_mem {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {col : Finset α → κ} {k : ℕ} {g : Equiv.Perm α} {γ : κ → κ} {q : ℕ}
    {L : List (ℕ × ℕ × ℕ × ℕ)} (hL : tableCheck k L = true)
    (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1) (hk : 2 ≤ k)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ) (hq : q.Prime) (hg : g ^ q = 1)
    (hg1 : g ≠ 1) :
    (q, g.support.card / q, (Finset.univ.filter (fun x => g x = x)).card,
      (Finset.univ.filter (fun i => γ i = i)).card) ∈ L := by
  have hadm := prime_symmetry_admissible hα hκ hk hinj hsym hq hg hg1
  have hqk : q ≤ k + 1 := by
    by_contra h
    exact hg1 (no_symmetry_large_prime hα hκ hk hinj hsym hq (by omega) hg)
  obtain ⟨M, hM⟩ := card_support_eq_mul hq hg
  have hMd : g.support.card / q = M := by rw [hM, Nat.mul_div_cancel _ hq.pos]
  have hE : (Finset.univ.filter (fun x => g x = x)).card + M * q = 2 * k := by
    rw [← hM, card_fixed_add_support, hα]
  have hm1 : 1 ≤ M := by
    by_contra h0
    have : g.support.card = 0 := by rw [hM]; simp [show M = 0 by omega]
    exact hg1 (Equiv.Perm.support_eq_empty_iff.1 (Finset.card_eq_zero.1 this))
  have hf : (Finset.univ.filter (fun i => γ i = i)).card ≤ k + 1 :=
    hκ ▸ Finset.card_filter_le _ _
  have hE' : (Finset.univ.filter (fun x => g x = x)).card = 2 * k - M * q := by omega
  rw [hMd, hE'] at hadm ⊢
  exact mem_of_tableCheck hL hq hqk hm1 (by omega) hf hadm

/-- **Corollary 6.2.** At `k = 16` a symmetry `g ≠ 1` of prime order `q` with `m` cycles of length
`q`, `e` fixed points and `f` fixed colors has `(q, m, e, f)` in `types16`. -/
theorem prime_types_k16
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    (q, g.support.card / q, (Finset.univ.filter (fun x => g x = x)).card,
      (Finset.univ.filter (fun i => γ i = i)).card) ∈ types16 :=
  prime_type_mem tableCheck_k16 (Fintype.card_fin _) (Fintype.card_fin _) (by norm_num)
    (extInj_of_property hc) hsym hq hg hg1

/-- **Section 11, table.** The same at `k = 18`, with the list `types18`. -/
theorem prime_types_k18
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    (q, g.support.card / q, (Finset.univ.filter (fun x => g x = x)).card,
      (Finset.univ.filter (fun i => γ i = i)).card) ∈ types18 :=
  prime_type_mem tableCheck_k18 (Fintype.card_fin _) (Fintype.card_fin _) (by norm_num)
    (extInj_of_property hc) hsym hq hg hg1

/-- Every type in `types16` and `types18` is admissible, so Theorem 6.1 does not shorten the lists. -/
theorem types16_admissible :
    types16.all (fun x => Admissible 16 x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide +kernel

theorem types18_admissible :
    types18.all (fun x => Admissible 18 x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide +kernel

/-- The types at `k = 18` left after Corollaries 10.4, 12.4 and 14.2. -/
def types18' : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 9).map (fun a => (2, 18, 0, 2 * a + 3)) ++
  [(3, 11, 3, 1), (3, 12, 0, 1), (3, 12, 0, 4), (3, 12, 0, 7), (5, 7, 1, 4),
   (5, 7, 1, 9), (5, 7, 1, 14), (7, 5, 1, 5), (7, 5, 1, 12), (11, 3, 3, 8), (17, 2, 2, 2),
   (19, 1, 17, 0)]

lemma types18_refine : ∀ x ∈ types18, x ≠ (2, 17, 2, 1) → x ≠ (2, 18, 0, 1) →
    x ≠ (5, 6, 6, 4) → x ∈ types18' := by decide

/-- **Section 11, table, with Corollaries 10.4, 12.4 and 14.2.** At `k = 18` a symmetry `g ≠ 1`
of prime order has its type `(q, m, e, f)` in `types18'`: involutions are fixed-point-free and fix
at least 3 colors, and elements of order 5 have one fixed point. -/
theorem prime_types_k18'
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    (q, g.support.card / q, (Finset.univ.filter (fun x => g x = x)).card,
      (Finset.univ.filter (fun i => γ i = i)).card) ∈ types18' := by
  have h := prime_types_k18 c hc g γ hsym hq hg hg1
  have hfpf : q = 2 → (Finset.univ.filter (fun x => g x = x)).card = 0 := by
    rintro rfl
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ => involution_fpf_k18 c hc g γ hsym hg hg1 x
  refine types18_refine _ h ?_ ?_ ?_
  · intro he
    simp only [Prod.mk.injEq] at he
    have := hfpf he.1
    omega
  · intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -, -, hf⟩ := he
    have := fpf_involution_fixed_colors_k18 c hc g γ hsym hg (fun x => by
      have h0 := hfpf rfl
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ x))
    omega
  · intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -, he6, -⟩ := he
    exact symmetry_order_five c hc g γ hsym hg he6

end Tables

section Residue

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {col : Finset α → κ} {k : ℕ} {g : Equiv.Perm α} {γ : κ → κ} {q : ℕ}

/-- **Corollary 14.3.** Let `s₀ = (k - 1) % q + 1` be the least positive residue of `k` modulo `q`.
A symmetry `g ≠ 1` of prime order `q` fixes at most `s₀` points, or exactly `2 s₀` points and
then exactly `s₀ + 1` colors. -/
theorem fixed_points_residue (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hk : 1 ≤ k) (hinj : ExtInj col k) (hsym : IsSymm col k g γ) (hq : q.Prime)
    (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≤ (k - 1) % q + 1 ∨
      ((Finset.univ.filter (fun x => g x = x)).card = 2 * ((k - 1) % q + 1) ∧
        (Finset.univ.filter (fun i => γ i = i)).card = (k - 1) % q + 1 + 1) := by
  set e := (Finset.univ.filter (fun x => g x = x)).card with he
  by_cases hle : e ≤ (k - 1) % q + 1
  · exact Or.inl hle
  right
  have hek := (fixed_points_le_prime hα hκ hinj hsym hq hg hg1).1
  have hsupp : e + g.support.card = 2 * k := by rw [he, card_fixed_add_support, hα]
  have hdiv : (k - 1) / q * q + ((k - 1) % q + 1) = k := by
    have := Nat.div_add_mod (k - 1) q
    rw [mul_comm] at this
    omega
  obtain ⟨I, hI, hInf, hIc⟩ := exists_invariant_cycles (g := g) hq hg (i := (k - 1) / q)
    (by omega)
  have h := fixed_points_steiner hα hκ hinj hsym hI hInf (s := (k - 1) % q + 1) (by omega)
    (by omega) (by omega)
  exact ⟨h.1, h.2.1⟩

end Residue

section Involutions

/-- **Involutions with at least four fixed points.** For even `k ≥ 6`, an involutory symmetry
`g ≠ 1` fixes 0 or 2 points. Section 14 with `s = 2` forces exactly 4 fixed points, and then
invariant `(k+1)`-sets with one and with three fixed points would give 1 and 3 fixed colors
(Theorem 6.1(1)). -/
theorem involution_fixed_le_two {k : ℕ} (hk : 6 ≤ k) (hkev : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≤ 2 := by
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  set e := (Finset.univ.filter (fun x => g x = x)).card with he
  have hsupp : e + g.support.card = 2 * k := by rw [he, card_fixed_add_support, hα]
  obtain ⟨n, hn⟩ := card_support_eq_mul Nat.prime_two hg
  have hle := (fixed_points_le_prime hα hκ hinj hsym Nat.prime_two hg hg1).1
  by_contra h3
  -- Section 14 with `s = 2`: `e = 4`
  obtain ⟨I, hI, hInf, hIc⟩ := exists_invariant_cycles (g := g) Nat.prime_two hg
    (i := (k - 2) / 2) (by omega)
  have he4 := (fixed_points_steiner hα hκ hinj hsym hI hInf (s := 2) (by omega) (by omega)
    (by omega)).1
  -- invariant `(k+1)`-sets with one and with three fixed points
  obtain ⟨K1, hK1, hK1c, hK1f, -, -⟩ := exists_invariant_type (g := g) Nat.prime_two hg
    (j := k / 2) (t := 1) (by omega) (by omega)
  obtain ⟨K3, hK3, hK3c, hK3f, -, -⟩ := exists_invariant_type (g := g) Nat.prime_two hg
    (j := (k - 2) / 2) (t := 3) (by omega) (by omega)
  have f1 := fixedColors_card_del hκ (by omega) hinj hsym hK1 (by rw [hK1c]; omega)
  have f3 := fixedColors_card_del hκ (by omega) hinj hsym hK3 (by rw [hK3c]; omega)
  rw [hK1f] at f1
  rw [hK3f] at f3
  omega

/-- If no involutory symmetry has exactly two fixed points, every involutory symmetry is
fixed-point-free. -/
theorem involution_fpf_of_ne_two {k : ℕ} (hk : 6 ≤ k) (hkev : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1)
    (h2 : (Finset.univ.filter (fun x => g x = x)).card ≠ 2) : ∀ x, g x ≠ x := by
  have hle := involution_fixed_le_two hk hkev c hc g γ hsym hg hg1
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hsupp : (Finset.univ.filter (fun x => g x = x)).card + g.support.card = 2 * k := by
    rw [card_fixed_add_support, hα]
  obtain ⟨n, hn⟩ := card_support_eq_mul Nat.prime_two hg
  have he0 : (Finset.univ.filter (fun x => g x = x)).card = 0 := by omega
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at he0
  exact he0 (Finset.mem_univ x) hx

/-- **Corollary 12.5 at k = 22.** Every involutory symmetry is fixed-point-free, and the symmetry
group contains no `D_23`. -/
theorem involution_fpf_k22
    (c : {s : Finset (Fin (2 * 22)) // s.card = 22} → Fin (22 + 1))
    (hc : ∀ A : Finset (Fin (2 * 22)), A.card = 22 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 22)) // s.card = 22} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (22 + 1))))
    (g : Equiv.Perm (Fin (2 * 22))) (γ : Fin (22 + 1) → Fin (22 + 1))
    (hsym : IsSymm (colExt c) 22 g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) : ∀ x, g x ≠ x :=
  involution_fpf_of_ne_two (by norm_num) (by norm_num) c hc g γ hsym hg hg1
    (no_involution_two_fixed_k22 c hc g γ hsym hg)

/-- **Corollary 12.5 at k = 30.** -/
theorem involution_fpf_k30
    (c : {s : Finset (Fin (2 * 30)) // s.card = 30} → Fin (30 + 1))
    (hc : ∀ A : Finset (Fin (2 * 30)), A.card = 30 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 30)) // s.card = 30} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (30 + 1))))
    (g : Equiv.Perm (Fin (2 * 30))) (γ : Fin (30 + 1) → Fin (30 + 1))
    (hsym : IsSymm (colExt c) 30 g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) : ∀ x, g x ≠ x :=
  involution_fpf_of_ne_two (by norm_num) (by norm_num) c hc g γ hsym hg hg1
    (no_involution_two_fixed_k30 c hc g γ hsym hg)

/-- **Corollary 12.5 at k = 46.** -/
theorem involution_fpf_k46
    (c : {s : Finset (Fin (2 * 46)) // s.card = 46} → Fin (46 + 1))
    (hc : ∀ A : Finset (Fin (2 * 46)), A.card = 46 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 46)) // s.card = 46} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (46 + 1))))
    (g : Equiv.Perm (Fin (2 * 46))) (γ : Fin (46 + 1) → Fin (46 + 1))
    (hsym : IsSymm (colExt c) 46 g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) : ∀ x, g x ≠ x :=
  involution_fpf_of_ne_two (by norm_num) (by norm_num) c hc g γ hsym hg hg1
    (no_involution_two_fixed_k46 c hc g γ hsym hg)

/-- **No `D_23` at k = 22.** No involutory symmetry normalizes a subgroup of order 23. -/
theorem no_involution_normalizing_k22
    (c : {s : Finset (Fin (2 * 22)) // s.card = 22} → Fin (22 + 1))
    (hc : ∀ A : Finset (Fin (2 * 22)), A.card = 22 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 22)) // s.card = 22} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (22 + 1))))
    (g σ : Equiv.Perm (Fin (2 * 22))) (δ : Fin (22 + 1) → Fin (22 + 1))
    (hσs : IsSymm (colExt c) 22 σ δ) (hg : g ^ (22 + 1) = 1) (hg1 : g ≠ 1) (hσ : σ ^ 2 = 1)
    (hσ1 : σ ≠ 1) (hnorm : ∃ j : ℕ, σ * g * σ⁻¹ = g ^ j) : False :=
  no_fpf_involution_normalizing (by norm_num) (by norm_num) g σ hg hg1 hσ
    (involution_fpf_k22 c hc σ δ hσs hσ hσ1) hnorm

/-- **No `D_31` at k = 30.** -/
theorem no_involution_normalizing_k30
    (c : {s : Finset (Fin (2 * 30)) // s.card = 30} → Fin (30 + 1))
    (hc : ∀ A : Finset (Fin (2 * 30)), A.card = 30 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 30)) // s.card = 30} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (30 + 1))))
    (g σ : Equiv.Perm (Fin (2 * 30))) (δ : Fin (30 + 1) → Fin (30 + 1))
    (hσs : IsSymm (colExt c) 30 σ δ) (hg : g ^ (30 + 1) = 1) (hg1 : g ≠ 1) (hσ : σ ^ 2 = 1)
    (hσ1 : σ ≠ 1) (hnorm : ∃ j : ℕ, σ * g * σ⁻¹ = g ^ j) : False :=
  no_fpf_involution_normalizing (by norm_num) (by norm_num) g σ hg hg1 hσ
    (involution_fpf_k30 c hc σ δ hσs hσ hσ1) hnorm

/-- **No `D_47` at k = 46.** -/
theorem no_involution_normalizing_k46
    (c : {s : Finset (Fin (2 * 46)) // s.card = 46} → Fin (46 + 1))
    (hc : ∀ A : Finset (Fin (2 * 46)), A.card = 46 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 46)) // s.card = 46} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (46 + 1))))
    (g σ : Equiv.Perm (Fin (2 * 46))) (δ : Fin (46 + 1) → Fin (46 + 1))
    (hσs : IsSymm (colExt c) 46 σ δ) (hg : g ^ (46 + 1) = 1) (hg1 : g ≠ 1) (hσ : σ ^ 2 = 1)
    (hσ1 : σ ≠ 1) (hnorm : ∃ j : ℕ, σ * g * σ⁻¹ = g ^ j) : False :=
  no_fpf_involution_normalizing (by norm_num) (by norm_num) g σ hg hg1 hσ
    (involution_fpf_k46 c hc σ δ hσs hσ hσ1) hnorm

end Involutions

end Erdos835
