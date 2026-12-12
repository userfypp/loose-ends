module

public import problems.erdos_0835.lean.involution
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős #835: symmetries of prime order at k = 16 (Theorem 6.1(3), Corollary 6.2)

* `card_modEq_filter_fixed`: a finset invariant under a map whose `q`-th iterate is the identity
  (`q` prime) has as many elements as fixed points, modulo `q`.
* `blocks_containing`: in a color class, the number `L` of blocks containing an `s`-set satisfies
  `L * (k - s) = C(2k - s, k - 1 - s)`.
* `invariant_blocks_modEq` (Theorem 6.1(3)): for a symmetry `(g, γ)` with `g ^ q = 1`, a color
  `i` fixed by `γ` and a `g`-invariant `s`-set `T`, the number of `g`-invariant blocks of color
  `i` containing `T` is congruent to `L` modulo `q`.
* `no_symmetry_order_eleven`, `no_symmetry_order_thirteen` (part of Corollary 6.2): a coloring
  with property `P(16)` has no symmetry of order 11 or 13.
-/

@[expose] public section

namespace Erdos835

open Finset

section ModEq

variable {β : Type*} [DecidableEq β]

/-- A finset invariant under `f` with `f^[q] = id`, `q` prime, has as many elements as fixed
points of `f`, modulo `q`. -/
theorem card_modEq_filter_fixed {q : ℕ} [Fact q.Prime] (f : β → β) (hf : f^[q] = id)
    (X : Finset β) (hX : ∀ x ∈ X, f x ∈ X) :
    X.card ≡ (X.filter (fun x => f x = x)).card [MOD q] := by
  classical
  let fX : X → X := fun x => ⟨f x, hX x x.2⟩
  have hit : ∀ n (x : X), (fX^[n] x).1 = f^[n] x.1 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hfX : fX^[q ^ 1] = id := by
    funext x
    apply Subtype.ext
    rw [pow_one, hit, hf]
    rfl
  have h := Equiv.Perm.card_fixedPoints_modEq (p := q) (n := 1) hfX
  rw [Fintype.card_coe] at h
  convert h using 1
  rw [← Fintype.card_coe]
  symm
  refine Fintype.card_congr
    { toFun := fun y => ⟨y.1.1, Finset.mem_filter.2 ⟨y.1.2, congrArg Subtype.val y.2⟩⟩
      invFun := fun z => ⟨⟨z.1, (Finset.mem_filter.1 z.2).1⟩,
        Subtype.ext (Finset.mem_filter.1 z.2).2⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl }

end ModEq

section General

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {col : Finset α → κ} {k : ℕ} {g : Equiv.Perm α} {γ : κ → κ}

omit [Fintype α] [DecidableEq α] in
lemma iterate_map_perm (n : ℕ) (B : Finset α) :
    (fun B : Finset α => B.map g.toEmbedding)^[n] B = B.map (g ^ n).toEmbedding := by
  induction n with
  | zero => ext x; simp [Equiv.Perm.one_def]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.map_map]
    congr 1
    ext x
    simp [pow_succ']

/-- A color class is an `S(k-1, k, 2k)`. -/
theorem color_class_steiner (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hk : 1 ≤ k) (i : κ) :
    IsSteiner (Finset.univ.filter (fun B : Finset α => B.card = k ∧ col B = i)) (k - 1) k := by
  refine ⟨fun B hB => (Finset.mem_filter.1 hB).2.1, fun T hT => ?_⟩
  have hWc : T.card + 1 = k := by omega
  obtain ⟨y, hyT, hyi⟩ := ext_surj hα hκ hinj hWc i
  refine ⟨insert y T, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hyi⟩,
    Finset.subset_insert _ _⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hyT]; omega
  · rintro B ⟨hB, hTB⟩
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    obtain ⟨z, hzT, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hTB, by omega⟩
    rw [hinj T hWc z y hzT hyT (hBi.trans hyi.symm)]

/-- The extension count holds for a single design, without a coloring. -/
theorem IsSteiner.blocks_through (hα : Fintype.card α = 2 * k)
    {S : Finset (Finset α)} (hS : IsSteiner S (k - 1) k)
    {T : Finset α} (hTk : T.card + 1 ≤ k) :
    (S.filter (fun B => T ⊆ B)).card * (k - T.card) =
      (2 * k - T.card).choose (k - 1 - T.card) := by
  set 𝓑 := S.filter (fun B => T ⊆ B) with h𝓑
  set 𝓤 := Finset.univ.filter (fun U : Finset α => U.card + 1 = k ∧ T ⊆ U) with h𝓤
  have h1 : ∑ B ∈ 𝓑, (𝓤.filter (· ⊆ B)).card = ∑ U ∈ 𝓤, (𝓑.filter (U ⊆ ·)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have h2 : ∀ U ∈ 𝓤, (𝓑.filter (U ⊆ ·)).card = 1 := by
    intro U hU
    obtain ⟨hUc, hTU⟩ := (Finset.mem_filter.1 hU).2
    obtain ⟨D, ⟨hD, hUD⟩, hu⟩ := hS.2 U (by omega)
    rw [Finset.card_eq_one]
    refine ⟨D, ?_⟩
    ext B
    simp only [h𝓑, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu B ⟨h.1.1, h.2⟩, by
      rintro rfl
      exact ⟨⟨hD, hTU.trans hUD⟩, hUD⟩⟩
  have h3 : ∀ B ∈ 𝓑, (𝓤.filter (· ⊆ B)).card = k - T.card := by
    intro B hB
    obtain ⟨hBS, hTB⟩ := Finset.mem_filter.1 hB
    have hBc := hS.1 B hBS
    have heq : 𝓤.filter (· ⊆ B) = (B \ T).image (fun x => B.erase x) := by
      ext U
      simp only [h𝓤, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hUc, hTU⟩, hUB⟩
        obtain ⟨x, hxU, hx⟩ := Finset.exists_eq_insert_iff.2 ⟨hUB, by omega⟩
        refine ⟨x, ⟨hx ▸ Finset.mem_insert_self x U, fun h => hxU (hTU h)⟩, ?_⟩
        rw [← hx, Finset.erase_insert hxU]
      · rintro ⟨x, ⟨hxB, hxT⟩, rfl⟩
        refine ⟨⟨?_, fun y hy => Finset.mem_erase.2 ⟨fun h => hxT (h ▸ hy), hTB hy⟩⟩,
          Finset.erase_subset _ _⟩
        rw [Finset.card_erase_of_mem hxB]; omega
    rw [heq, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hTB, hBc]
    intro x hx y hy hxy
    by_contra hne
    have hx' : x ∈ B.erase y := Finset.mem_erase.2 ⟨hne, (Finset.mem_sdiff.1 hx).1⟩
    simp only at hxy
    rw [← hxy] at hx'
    simp at hx'
  have h4 : 𝓤.card = (2 * k - T.card).choose (k - 1 - T.card) := by
    have heq : 𝓤 = (Tᶜ.powersetCard (k - 1 - T.card)).image (· ∪ T) := by
      ext U
      simp only [h𝓤, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hUc, hTU⟩
        refine ⟨U \ T, ⟨fun x hx => Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2, ?_⟩,
          Finset.sdiff_union_of_subset hTU⟩
        rw [Finset.card_sdiff_of_subset hTU]; omega
      · rintro ⟨V, ⟨hVT, hVc⟩, rfl⟩
        refine ⟨?_, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint]
        · omega
        · rw [Finset.disjoint_left]
          intro x hxV hxT
          exact Finset.mem_compl.1 (hVT hxV) hxT
    rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_compl, hα]
    intro V hV W hW hVW
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hV hW
    have hVd : Disjoint V T := Finset.disjoint_left.2 fun x hx hxT =>
      Finset.mem_compl.1 (hV.1 hx) hxT
    have hWd : Disjoint W T := Finset.disjoint_left.2 fun x hx hxT =>
      Finset.mem_compl.1 (hW.1 hx) hxT
    simp only at hVW
    rw [← Finset.union_sdiff_cancel_right hVd, hVW, Finset.union_sdiff_cancel_right hWd]
  rw [← h4, Finset.card_eq_sum_ones 𝓤, ← Finset.sum_congr rfl h2, ← h1,
    Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]

/-- In a color class, the number `L` of blocks containing an `s`-set `T` (with `s < k`) satisfies
`L * (k - s) = C(2k - s, k - 1 - s)`. -/
theorem blocks_containing (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (i : κ) {T : Finset α} (hTk : T.card + 1 ≤ k) :
    (Finset.univ.filter (fun B : Finset α => B.card = k ∧ col B = i ∧ T ⊆ B)).card *
      (k - T.card) = (2 * k - T.card).choose (k - 1 - T.card) := by
  have hS := color_class_steiner hα hκ hinj (by omega) i
  simpa only [Finset.filter_filter, and_assoc] using hS.blocks_through hα hTk

/-- **Theorem 6.1(3).** For a symmetry `(g, γ)` with `g ^ q = 1` (`q` prime), a color `i` fixed
by `γ` and a `g`-invariant set `T` with `|T| < k`, the number of `g`-invariant blocks of color `i`
containing `T` is congruent modulo `q` to the number `L` of all blocks of color `i` containing
`T`, where `L * (k - |T|) = C(2k - |T|, k - 1 - |T|)`. -/
theorem invariant_blocks_modEq (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ) {q : ℕ} [Fact q.Prime] (hg : g ^ q = 1)
    {i : κ} (hi : γ i = i) {T : Finset α} (hT : T.map g.toEmbedding = T)
    (hTk : T.card + 1 ≤ k) :
    ∃ L, L * (k - T.card) = (2 * k - T.card).choose (k - 1 - T.card) ∧
      (Finset.univ.filter (fun B : Finset α =>
        (B.card = k ∧ col B = i ∧ T ⊆ B) ∧ B.map g.toEmbedding = B)).card ≡ L [MOD q] := by
  refine ⟨_, blocks_containing hα hκ hinj i hTk, ?_⟩
  rw [← Finset.filter_filter]
  refine (card_modEq_filter_fixed (fun B : Finset α => B.map g.toEmbedding) ?_ _ ?_).symm
  · funext B
    rw [iterate_map_perm, hg]
    ext x; simp [Equiv.Perm.one_def]
  · intro B hB
    obtain ⟨hBc, hBi, hTB⟩ := (Finset.mem_filter.1 hB).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.card_map, hBc], ?_, ?_⟩
    · rw [hsym B hBc, hBi, hi]
    · rw [← hT]; exact Finset.map_subset_map.2 hTB

omit [Fintype α] [Fintype κ] [DecidableEq κ] in
/-- A `g`-invariant set of points moved by `g` has size divisible by `q` when `g ^ q = 1`. -/
lemma card_moved_dvd {q : ℕ} [Fact q.Prime] (hg : g ^ q = 1) {X : Finset α}
    (hX : ∀ x ∈ X, g x ∈ X) (hXm : ∀ x ∈ X, g x ≠ x) : q ∣ X.card := by
  have hgq : (⇑g)^[q] = id := by
    rw [← Equiv.Perm.coe_pow, hg]; rfl
  have h := card_modEq_filter_fixed g hgq X hX
  rw [Finset.filter_false_of_mem hXm, Finset.card_empty] at h
  exact Nat.dvd_of_mod_eq_zero h

omit [Fintype κ] [DecidableEq κ] in
/-- If `g ^ q = 1` and `g` moves exactly `2q` points, `k < 2q`, and `T` is a set of `k - q`
fixed points, then at most two `g`-invariant `k`-sets contain `T`. -/
theorem two_cycles_bound {q : ℕ} [Fact q.Prime] (hg : g ^ q = 1)
    (hα : Fintype.card α = 2 * k) (hsupp : g.support.card = 2 * q) (hkq : k < 2 * q)
    {T : Finset α} (hTfix : ∀ x ∈ T, g x = x) (hTc : T.card + q = k)
    (𝓐 : Finset (Finset α))
    (h𝓐 : ∀ A ∈ 𝓐, A.card = k ∧ T ⊆ A ∧ A.map g.toEmbedding = A) : 𝓐.card ≤ 2 := by
  have hq := (Fact.out : q.Prime)
  have hmem : ∀ A ∈ 𝓐, ∀ x ∈ A, g x ∈ A := by
    intro A hA x hx
    rw [← (h𝓐 A hA).2.2]
    exact Finset.mem_map_of_mem _ hx
  set X : Finset α → Finset α := fun A => A.filter (fun x => g x ≠ x) with hXdef
  have hXinv : ∀ A ∈ 𝓐, ∀ x ∈ X A, g x ∈ X A := by
    intro A hA x hx
    obtain ⟨hxA, hxm⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hmem A hA x hxA, fun h => hxm (g.injective h)⟩
  have hXm : ∀ A, ∀ x ∈ X A, g x ≠ x := fun A x hx => (Finset.mem_filter.1 hx).2
  have hFc : (Finset.univ.filter (fun x => g x = x)).card = 2 * k - 2 * q := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun x => g x = x)
    rw [Finset.card_univ, hα] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [← hs, hsupp] at this
    omega
  -- each A is T together with q moved points
  have hXc : ∀ A ∈ 𝓐, (X A).card = q ∧ A = T ∪ X A := by
    intro A hA
    obtain ⟨hAc, hTA, -⟩ := h𝓐 A hA
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => g x = x)
    have hYF : A.filter (fun x => g x = x) ⊆ Finset.univ.filter (fun x => g x = x) :=
      fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
    have hTY : T ⊆ A.filter (fun x => g x = x) :=
      fun x hx => Finset.mem_filter.2 ⟨hTA hx, hTfix x hx⟩
    have h1 := Finset.card_le_card hYF
    have h2 := Finset.card_le_card hTY
    have hd := card_moved_dvd hg (hXinv A hA) (hXm A)
    have hXA : (X A).card = (A.filter (fun x => ¬ g x = x)).card := rfl
    have hpos : 0 < (X A).card := by omega
    have hle : (X A).card ≤ q := by omega
    have hXq : (X A).card = q := le_antisymm hle (Nat.le_of_dvd hpos hd)
    have hYT : A.filter (fun x => g x = x) = T :=
      (Finset.eq_of_subset_of_card_le hTY (by omega)).symm
    refine ⟨hXq, ?_⟩
    rw [← hYT]
    exact (Finset.filter_union_filter_not_eq _ A).symm
  -- distinct members give disjoint sets of moved points
  have hdisj : (𝓐 : Set (Finset α)).PairwiseDisjoint X := by
    intro A hA A' hA' hne
    rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
    by_contra hZ
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hZ
    have hZinv : ∀ x ∈ X A ∩ X A', g x ∈ X A ∩ X A' := fun x hx =>
      Finset.mem_inter.2 ⟨hXinv A hA x (Finset.mem_inter.1 hx).1,
        hXinv A' hA' x (Finset.mem_inter.1 hx).2⟩
    have hd := card_moved_dvd hg hZinv (fun x hx => hXm A x (Finset.mem_inter.1 hx).1)
    have hpos : 0 < (X A ∩ X A').card := Finset.card_pos.2 ⟨z, hz⟩
    have hq1 := Nat.le_of_dvd hpos hd
    have e1 : X A ∩ X A' = X A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [(hXc A hA).1]; exact hq1)
    have e2 : X A ∩ X A' = X A' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [(hXc A' hA').1]; exact hq1)
    apply hne
    rw [(hXc A hA).2, (hXc A' hA').2, ← e1, e2]
  have hsub : 𝓐.biUnion X ⊆ g.support := by
    intro x hx
    obtain ⟨A, _, hxA⟩ := Finset.mem_biUnion.1 hx
    exact Equiv.Perm.mem_support.2 (hXm A x hxA)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun A hA => (hXc A hA).1),
    Finset.sum_const, smul_eq_mul, hsupp] at hcard
  exact Nat.le_of_mul_le_mul_right hcard hq.pos

end General

/-- A symmetry of prime order `q` with `10 < q ≤ 15` of a coloring with property `P(16)` is
trivial, provided `2 < (17 - q) * (L % q)` for the number `L` with
`L * q = C(16 + q, q - 1)` (the number of blocks of a color containing `16 - q` points). -/
theorem no_symmetry_prime_order_k16 {q : ℕ} (hq : q.Prime) (hq8 : 10 < q) (hq16 : q ≤ 15)
    (hnum : ∀ L, L * q = (16 + q).choose (q - 1) → 2 < (17 - q) * (L % q))
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) (hg : g ^ q = 1) : g = 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * 16)) = 2 * 16 := Fintype.card_fin _
  have hκ : Fintype.card (Fin (16 + 1)) = 16 + 1 := Fintype.card_fin _
  set F := Finset.univ.filter (fun x => g x = x) with hF
  have hsuppF : g.support.card + F.card = 2 * 16 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * 16))))
      (fun x => g x = x)
    rw [Finset.card_univ, hα] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hs, add_comm]
    convert this using 2
  have hfix_of_F : ∀ {T : Finset (Fin (2 * 16))}, T ⊆ F → ∀ x ∈ T, g x = x :=
    fun hT x hx => (Finset.mem_filter.1 (hT hx)).2
  -- number of fixed colors from an invariant 17-set made of i cycles and fixed points
  have hfc : ∀ i, i * q ≤ g.support.card → i * q ≤ 17 → 17 - i * q ≤ F.card →
      (Finset.univ.filter (fun j => γ j = j)).card = 17 - i * q := by
    intro i hi hi17 hiF
    obtain ⟨I, hI, hInf, hIc⟩ := exists_invariant_cycles (g := g) hq hg hi
    obtain ⟨F1, hF1F, hF1c⟩ := Finset.exists_subset_card_eq (s := F) (n := 17 - i * q) hiF
    have hIF : Disjoint I F := by
      rw [Finset.disjoint_left]
      intro x hx hxF
      exact hInf x hx (Finset.mem_filter.1 hxF).2
    have h := fixedColors_card_del hκ (by omega) hinj hsym
      (map_union_fixed hI (hfix_of_F hF1F))
      (by rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hF1F hIF)]; omega)
    have hK : (I ∪ F1).filter (fun x => g x = x) = F1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hfx⟩
        · exact absurd hfx (hInf x hx)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hfix_of_F hF1F x hx⟩
    rw [h, hK, hF1c]
  obtain ⟨n, hn⟩ := card_support_eq_mul hq hg
  have hn2 : n ≤ 2 := by
    by_contra h
    have : 3 * q ≤ n * q := Nat.mul_le_mul_right q (by omega)
    omega
  interval_cases n
  · -- no moved point
    rw [zero_mul, Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at hn
    exact hn
  · -- one cycle: invariant 17-sets with one cycle and with no cycle
    exfalso
    have h1 := hfc 1 (by omega) (by omega) (by omega)
    have h0 := hfc 0 (by omega) (by omega) (by omega)
    rw [h1] at h0
    have := hq.two_le
    omega
  · -- two cycles
    exfalso
    have hf := hfc 1 (by omega) (by omega) (by omega)
    rw [one_mul] at hf
    obtain ⟨T, hTF, hTc⟩ := Finset.exists_subset_card_eq (s := F) (n := 16 - q) (by omega)
    have hT : T.map g.toEmbedding = T := by
      have := map_union_fixed (I := ∅) (g := g) (by simp) (hfix_of_F hTF)
      simpa using this
    -- the invariant blocks of all fixed colors
    set 𝓐 := (Finset.univ.filter (fun j => γ j = j)).biUnion (fun j =>
      Finset.univ.filter (fun B : Finset (Fin (2 * 16)) =>
        (B.card = 16 ∧ colExt c B = j ∧ T ⊆ B) ∧ B.map g.toEmbedding = B)) with h𝓐
    have hbound := two_cycles_bound (k := 16) hg hα (by omega) (by omega) (hfix_of_F hTF)
      (by omega) 𝓐 (by
        intro A hA
        obtain ⟨j, _, hAj⟩ := Finset.mem_biUnion.1 hA
        obtain ⟨⟨hAc, _, hTA⟩, hAinv⟩ := (Finset.mem_filter.1 hAj).2
        exact ⟨hAc, hTA, hAinv⟩)
    have hcard : 𝓐.card = ∑ j ∈ Finset.univ.filter (fun j => γ j = j),
        (Finset.univ.filter (fun B : Finset (Fin (2 * 16)) =>
          (B.card = 16 ∧ colExt c B = j ∧ T ⊆ B) ∧ B.map g.toEmbedding = B)).card := by
      rw [h𝓐, Finset.card_biUnion]
      intro j _ j' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro B hB hB'
      exact hne (((Finset.mem_filter.1 hB).2.1.2.1).symm.trans (Finset.mem_filter.1 hB').2.1.2.1)
    -- each summand is at least L % q
    have hlow : ∀ j ∈ Finset.univ.filter (fun j => γ j = j), ∃ L, L * q =
        (16 + q).choose (q - 1) ∧ L % q ≤
        (Finset.univ.filter (fun B : Finset (Fin (2 * 16)) =>
          (B.card = 16 ∧ colExt c B = j ∧ T ⊆ B) ∧ B.map g.toEmbedding = B)).card := by
      intro j hj
      obtain ⟨L, hL, hmod⟩ := invariant_blocks_modEq hα hκ hinj hsym hg
        (Finset.mem_filter.1 hj).2 hT (by omega)
      rw [hTc] at hL
      have e1 : 16 - (16 - q) = q := by omega
      have e2 : 2 * 16 - (16 - q) = 16 + q := by omega
      have e3 : 16 - 1 - (16 - q) = q - 1 := by omega
      rw [e1, e2, e3] at hL
      refine ⟨L, hL, ?_⟩
      calc L % q = _ := hmod.symm
        _ ≤ _ := Nat.mod_le _ _
    obtain ⟨L0, hL0⟩ : ∃ L0, L0 * q = (16 + q).choose (q - 1) := by
      obtain ⟨j, hj⟩ : (Finset.univ.filter (fun j => γ j = j)).Nonempty := by
        rw [← Finset.card_pos, hf]; omega
      obtain ⟨L, hL, -⟩ := hlow j hj
      exact ⟨L, hL⟩
    have hsum : (17 - q) * (L0 % q) ≤ 𝓐.card := by
      rw [hcard, ← hf, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨L, hL, hle⟩ := hlow j hj
      have : L = L0 := by
        have := hq.pos
        exact Nat.eq_of_mul_eq_mul_right this (hL.trans hL0.symm)
      rw [← this]; exact hle
    have := hnum L0 hL0
    omega

/-- **Corollary 6.2, q = 11.** A coloring with property `P(16)` has no symmetry of order 11. -/
theorem no_symmetry_order_eleven
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) (hg : g ^ 11 = 1) : g = 1 :=
  no_symmetry_prime_order_k16 (by norm_num) (by norm_num) (by norm_num)
    (fun L hL => by
      have h : (16 + 11).choose (11 - 1) = 8436285 := by decide +kernel
      rw [h] at hL
      have : L = 766935 := by omega
      subst this; norm_num) c hc g γ hsym hg

/-- **Corollary 6.2, q = 13.** A coloring with property `P(16)` has no symmetry of order 13. -/
theorem no_symmetry_order_thirteen
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) (hg : g ^ 13 = 1) : g = 1 :=
  no_symmetry_prime_order_k16 (by norm_num) (by norm_num) (by norm_num)
    (fun L hL => by
      have h : (16 + 13).choose (13 - 1) = 51895935 := by decide +kernel
      rw [h] at hL
      have : L = 3991995 := by omega
      subst this; norm_num) c hc g γ hsym hg

end Erdos835
