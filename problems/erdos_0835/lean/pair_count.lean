module

public import problems.erdos_0835.lean.color_fixing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Erdős #835: block counts relative to an involution (Section 12)

For a permutation `σ` with `σ ∘ σ = id` and a finite set `X`, `sng σ X` is the number of points
of `X` whose partner `σ x` lies outside `X`. Deleting a point changes `sng` by `± 1`, so a weight
that depends only on `sng` can be chosen so that its sum over the `(j-1)`-subsets of a `j`-set is
any prescribed function of `sng`. Double counting over a Steiner system then gives linear
identities between block counts by type (Proposition 12.1 of the notes).
-/

@[expose] public section

namespace Erdos835

open Finset

section Pairs

variable {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)

/-- The number of points of `X` whose partner under `σ` is not in `X`. -/
def sng (X : Finset α) : ℕ := (X.filter (fun x => σ x ∉ X)).card

variable {σ}

lemma sng_erase_paired (hσ : ∀ z, σ (σ z) = z) {X : Finset α} {x : α} (hx : x ∈ X)
    (hxf : σ x ≠ x) (hp : σ x ∈ X) : sng σ (X.erase x) = sng σ X + 1 := by
  have h : (X.erase x).filter (fun z => σ z ∉ X.erase x) =
      insert (σ x) (X.filter (fun z => σ z ∉ X)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hzx, hzX⟩, hz⟩
      by_cases hzx' : σ z = x
      · left; rw [← hzx', hσ]
      · right; exact ⟨hzX, fun h => hz ⟨hzx', h⟩⟩
    · rintro (rfl | ⟨hzX, hz⟩)
      · exact ⟨⟨hxf, hp⟩, fun h => h.1 (hσ x)⟩
      · refine ⟨⟨fun h => ?_, hzX⟩, fun h => hz h.2⟩
        rw [h] at hz; exact hz hp
  rw [sng, h, Finset.card_insert_of_notMem]
  · rfl
  · intro h
    have := (Finset.mem_filter.1 h).2
    rw [hσ] at this
    exact this hx

lemma sng_erase_single (hσ : ∀ z, σ (σ z) = z) {X : Finset α} {x : α} (hx : x ∈ X)
    (hs : σ x ∉ X) :
    sng σ (X.erase x) + 1 = sng σ X := by
  have h : (X.erase x).filter (fun z => σ z ∉ X.erase x) =
      (X.filter (fun z => σ z ∉ X)).erase x := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hzx, hzX⟩, hz⟩
      refine ⟨hzx, hzX, fun h => hz ⟨fun h' => ?_, h⟩⟩
      rw [← h', hσ] at hs
      exact hs hzX
    · rintro ⟨hzx, hzX, hz⟩
      exact ⟨⟨hzx, hzX⟩, fun h => hz h.2⟩
  rw [sng, h, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hx, hs⟩)]
  have : 0 < (X.filter (fun z => σ z ∉ X)).card :=
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hs⟩⟩
  rw [sng]; omega

/-- Sum of a weight of `sng` over the subsets obtained by deleting one point. -/
lemma sum_erase_sng (hσ : ∀ z, σ (σ z) = z) {X : Finset α} (hX : ∀ x ∈ X, σ x ≠ x)
    (w : ℕ → ℚ) :
    ∑ x ∈ X, w (sng σ (X.erase x)) =
      (sng σ X : ℚ) * w (sng σ X - 1) + ((X.card - sng σ X : ℕ) : ℚ) * w (sng σ X + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not X (fun x => σ x ∉ X)]
  have h1 : ∀ x ∈ X.filter (fun x => σ x ∉ X), w (sng σ (X.erase x)) = w (sng σ X - 1) := by
    intro x hx
    obtain ⟨hxX, hs⟩ := Finset.mem_filter.1 hx
    have := sng_erase_single hσ hxX hs
    congr 1; omega
  have h2 : ∀ x ∈ X.filter (fun x => ¬ σ x ∉ X), w (sng σ (X.erase x)) = w (sng σ X + 1) := by
    intro x hx
    obtain ⟨hxX, hs⟩ := Finset.mem_filter.1 hx
    rw [sng_erase_paired hσ hxX (hX x hxX) (not_not.1 hs)]
  have hc := Finset.card_filter_add_card_filter_not (s := X) (fun x => σ x ∉ X)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have e : (X.filter (fun x => ¬ σ x ∉ X)).card = X.card - sng σ X := by
    rw [sng]; omega
  rw [e]
  rfl

/-- The points of `X` whose partner is in `X` come in pairs. -/
lemma two_dvd_card_sub_sng [Fintype α] (hσ : ∀ z, σ (σ z) = z) {X : Finset α}
    (hX : ∀ x ∈ X, σ x ≠ x) : 2 ∣ X.card - sng σ X := by
  have := Fact.mk Nat.prime_two
  have hσ2 : σ ^ 2 = 1 := by
    ext z; rw [pow_two, Equiv.Perm.mul_apply, hσ]; rfl
  have hc := Finset.card_filter_add_card_filter_not (s := X) (fun x => σ x ∉ X)
  have h := card_moved_dvd (X := X.filter (fun x => ¬ σ x ∉ X)) hσ2
    (fun x hx => by
      obtain ⟨hxX, hs⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨not_not.1 hs, ?_⟩
      rw [hσ]; exact not_not.2 hxX)
    (fun x hx => hX x (Finset.mem_filter.1 hx).1)
  rw [sng]
  convert h using 1
  omega

/-- Double counting of the pairs `(X, V)` with `V ⊆ X`, `|V| = |X| - 1`. -/
lemma sum_erase_eq (β : Finset α) (𝓕 : Finset (Finset α)) {j : ℕ} (hj : 1 ≤ j)
    (h𝓕 : ∀ X ∈ 𝓕, X ∈ β.powersetCard j) (f : Finset α → ℚ) :
    ∑ X ∈ 𝓕, ∑ z ∈ X, f (X.erase z) =
      ∑ V ∈ β.powersetCard (j - 1), ((𝓕.filter (fun X => V ⊆ X)).card : ℚ) * f V := by
  have inner : ∀ X ∈ 𝓕, ∑ z ∈ X, f (X.erase z) =
      ∑ V ∈ β.powersetCard (j - 1), if V ⊆ X then f V else 0 := by
    intro X hX
    obtain ⟨hXβ, hXc⟩ := Finset.mem_powersetCard.1 (h𝓕 X hX)
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun z _ => X.erase z)
    · intro z hz
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
        ⟨(Finset.erase_subset _ _).trans hXβ, ?_⟩, Finset.erase_subset _ _⟩
      rw [Finset.card_erase_of_mem hz, hXc]
    · intro z1 hz1 z2 hz2 h
      by_contra hne
      have : z2 ∈ X.erase z1 := Finset.mem_erase.2 ⟨Ne.symm hne, hz2⟩
      rw [h] at this
      exact (Finset.mem_erase.1 this).1 rfl
    · intro V hV
      obtain ⟨hV1, hVX⟩ := Finset.mem_filter.1 hV
      obtain ⟨-, hVc⟩ := Finset.mem_powersetCard.1 hV1
      obtain ⟨z, hzV, hz⟩ := Finset.exists_eq_insert_iff.2 ⟨hVX, by omega⟩
      refine ⟨z, hz ▸ Finset.mem_insert_self z V, ?_⟩
      rw [← hz, Finset.erase_insert hzV]
    · intro z hz; rfl
  rw [Finset.sum_congr rfl inner, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun V _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- A `(j-1)`-subset of `β` lies in `|β| - (j - 1)` of its `j`-subsets. -/
lemma card_supersets (β : Finset α) {j : ℕ} (hj : 1 ≤ j) {V : Finset α}
    (hV : V ∈ β.powersetCard (j - 1)) :
    ((β.powersetCard j).filter (fun X => V ⊆ X)).card = β.card - (j - 1) := by
  obtain ⟨hVβ, hVc⟩ := Finset.mem_powersetCard.1 hV
  rw [← hVc, ← Finset.card_sdiff_of_subset hVβ]
  symm
  apply Finset.card_bij (fun z _ => insert z V)
  · intro z hz
    obtain ⟨hzβ, hzV⟩ := Finset.mem_sdiff.1 hz
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.insert_subset hzβ hVβ, ?_⟩,
      Finset.subset_insert _ _⟩
    rw [Finset.card_insert_of_notMem hzV]; omega
  · intro z1 hz1 z2 hz2 h
    have hz1V := (Finset.mem_sdiff.1 hz1).2
    have : z1 ∈ insert z2 V := h ▸ Finset.mem_insert_self z1 V
    rcases Finset.mem_insert.1 this with h' | h'
    · exact h'
    · exact absurd h' hz1V
  · intro X hX
    obtain ⟨hX1, hVX⟩ := Finset.mem_filter.1 hX
    obtain ⟨hXβ, hXc⟩ := Finset.mem_powersetCard.1 hX1
    obtain ⟨z, hzV, hz⟩ := Finset.exists_eq_insert_iff.2 ⟨hVX, by omega⟩
    exact ⟨z, Finset.mem_sdiff.2 ⟨hXβ (hz ▸ Finset.mem_insert_self z V), hzV⟩, hz⟩

end Pairs

section Core

variable {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}

omit [Fintype α] in
lemma erase_erase_insert_insert {x y : α} {U : Finset α} (hxU : x ∉ U) (hyU : y ∉ U)
    (hxy : x ≠ y) : ((insert x (insert y U)).erase x).erase y = U := by
  rw [Finset.erase_insert (by simp [hxy, hxU]), Finset.erase_insert hyU]

/-- **Proposition 12.1, counting form.** Let `S` be an `S(m, m+1, 2m+2)` invariant under an
involution `σ` whose fixed points are `x` and `y`, and let `β` be the other `2m` points. Given
weights `w1`, `w2` and a constant `c0` with the stated local identities, the number `R` of
blocks through `x`, avoiding `y`, that meet every pair of `σ` in `β` at most once and have `m`
points in `β`, satisfies `(m + 2) R = T - c0 (m + 1) N0`, where `T` is the number of `m`-subsets
of `β` meeting every pair once and `N0` the number of unions of `(m - 1)/2` pairs. -/
theorem two_fixed_count (hσ : ∀ z, σ (σ z) = z) {x y : α} (hxy : x ≠ y)
    (hfix : ∀ z, σ z = z → z = x ∨ z = y) (hσx : σ x = x) (hσy : σ y = y)
    {m : ℕ} (hm : 2 ≤ m) (hm2 : m % 2 = 1) (hα : Fintype.card α = 2 * m + 2)
    {S : Finset (Finset α)} (hS : IsSteiner S m (m + 1))
    (hinv : ∀ B ∈ S, B.map σ.toEmbedding ∈ S)
    (w1 w2 : ℕ → ℚ) (c0 : ℚ)
    (hw1 : ∀ s, s ≤ m → s % 2 = 1 →
      (s : ℚ) * w1 (s - 1) + ((m - s : ℕ) : ℚ) * w1 (s + 1) = if s = m then 1 else 0)
    (hw2 : ∀ s, 2 ≤ s → s ≤ m - 1 → s % 2 = 0 →
      (s : ℚ) * w2 (s - 1) + ((m - 1 - s : ℕ) : ℚ) * w2 (s + 1) = w1 s)
    (hc0 : ((m - 1 : ℕ) : ℚ) * w2 1 = w1 0 - c0) :
    ((m : ℚ) + 2) * ((((Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y)).powersetCard m).filter
      (fun Y => insert x Y ∈ S ∧ sng σ Y = m)).card : ℚ) =
      ((((Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y)).powersetCard m).filter
        (fun Y => sng σ Y = m)).card : ℚ) -
      c0 * ((m : ℚ) + 1) * ((((Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y)).powersetCard
        (m - 1)).filter (fun U => sng σ U = 0)).card : ℚ) := by
  set β := Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y) with hβ
  have hβc : β.card = 2 * m := by
    have : β = (Finset.univ.erase x).erase y := by
      ext z; simp [hβ, and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hxy]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hα]
    omega
  have hmemβ : ∀ z, z ∈ β ↔ z ≠ x ∧ z ≠ y := fun z => by simp [hβ]
  have hXσ : ∀ X ⊆ β, ∀ z ∈ X, σ z ≠ z := by
    intro X hX z hz h
    have := (hmemβ z).1 (hX hz)
    rcases hfix z h with h' | h'
    · exact this.1 h'
    · exact this.2 h'
  have hsng_le : ∀ X : Finset α, sng σ X ≤ X.card := fun X => Finset.card_filter_le _ _
  have hpar : ∀ X ⊆ β, 2 ∣ X.card - sng σ X := fun X hX =>
    two_dvd_card_sub_sng hσ (hXσ X hX)
  -- local identities
  have hloc1 : ∀ Y ∈ β.powersetCard m,
      ∑ z ∈ Y, w1 (sng σ (Y.erase z)) = if sng σ Y = m then 1 else 0 := by
    intro Y hY
    obtain ⟨hYβ, hYc⟩ := Finset.mem_powersetCard.1 hY
    rw [sum_erase_sng hσ (hXσ Y hYβ) w1, hYc]
    have h1 := hsng_le Y
    have h2 := hpar Y hYβ
    rw [hYc] at h1 h2
    exact hw1 _ h1 (by omega)
  have hloc2 : ∀ U ∈ β.powersetCard (m - 1),
      ∑ z ∈ U, w2 (sng σ (U.erase z)) = w1 (sng σ U) - if sng σ U = 0 then c0 else 0 := by
    intro U hU
    obtain ⟨hUβ, hUc⟩ := Finset.mem_powersetCard.1 hU
    rw [sum_erase_sng hσ (hXσ U hUβ) w2, hUc]
    have h1 := hsng_le U
    have h2 := hpar U hUβ
    rw [hUc] at h1 h2
    by_cases hs0 : sng σ U = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs0), hs0]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero]
      rw [hc0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), sub_zero]
      exact hw2 _ (by omega) h1 (by omega)
  -- Steiner facts
  have hblock : ∀ W : Finset α, W.card = m → ∃! B, B ∈ S ∧ W ⊆ B := hS.2
  have hBc : ∀ B ∈ S, B.card = m + 1 := hS.1
  have hxβ : ∀ U ⊆ β, x ∉ U := fun U hU h => ((hmemβ x).1 (hU h)).1 rfl
  have hyβ : ∀ U ⊆ β, y ∉ U := fun U hU h => ((hmemβ y).1 (hU h)).2 rfl
  set D := (β.powersetCard (m - 1)).filter (fun U => insert x (insert y U) ∈ S) with hD
  set Rs := (β.powersetCard m).filter (fun Y => insert x Y ∈ S) with hRs
  -- (F1) every (m-2)-subset of β lies in exactly one member of D
  have hF1 : ∀ V ∈ β.powersetCard (m - 1 - 1), (D.filter (fun U => V ⊆ U)).card = 1 := by
    intro V hV
    obtain ⟨hVβ, hVc⟩ := Finset.mem_powersetCard.1 hV
    have hWc : (insert x (insert y V)).card = m := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxβ V hVβ]),
        Finset.card_insert_of_notMem (hyβ V hVβ), hVc]
      omega
    obtain ⟨B, ⟨hBS, hWB⟩, huniq⟩ := hblock _ hWc
    have hxB : x ∈ B := hWB (Finset.mem_insert_self _ _)
    have hyB : y ∈ B := hWB (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Finset.card_eq_one]
    refine ⟨(B.erase x).erase y, ?_⟩
    ext U
    simp only [hD, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hUP, hUS⟩, hVU⟩
      obtain ⟨hUβ, -⟩ := Finset.mem_powersetCard.1 hUP
      have := huniq _ ⟨hUS, Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hVU)⟩
      rw [← this, erase_erase_insert_insert (hxβ U hUβ) (hyβ U hUβ) hxy]
    · rintro rfl
      have hyB' : y ∈ B.erase x := Finset.mem_erase.2 ⟨Ne.symm hxy, hyB⟩
      refine ⟨⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro z hz
        obtain ⟨hzy, hz'⟩ := Finset.mem_erase.1 hz
        obtain ⟨hzx, -⟩ := Finset.mem_erase.1 hz'
        exact (hmemβ z).2 ⟨hzx, hzy⟩
      · rw [Finset.card_erase_of_mem hyB', Finset.card_erase_of_mem hxB, hBc B hBS]
        omega
      · rw [Finset.insert_erase hyB', Finset.insert_erase hxB]; exact hBS
      · intro z hz
        have hzB := hWB (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
        have hzβ := (hmemβ z).1 (hVβ hz)
        exact Finset.mem_erase.2 ⟨hzβ.2, Finset.mem_erase.2 ⟨hzβ.1, hzB⟩⟩
  -- (F2) an (m-1)-subset of β lies in D or in exactly one member of Rs
  have hF2 : ∀ U ∈ β.powersetCard (m - 1), ((Rs.filter (fun Y => U ⊆ Y)).card : ℚ) =
      1 - if insert x (insert y U) ∈ S then 1 else 0 := by
    intro U hU
    obtain ⟨hUβ, hUc⟩ := Finset.mem_powersetCard.1 hU
    have hWc : (insert x U).card = m := by
      rw [Finset.card_insert_of_notMem (hxβ U hUβ), hUc]; omega
    obtain ⟨B, ⟨hBS, hWB⟩, huniq⟩ := hblock _ hWc
    obtain ⟨z, hzW, hzB⟩ := Finset.exists_eq_insert_iff.2 ⟨hWB, by rw [hBc B hBS, hWc]⟩
    have hRsB : ∀ Y ∈ Rs, U ⊆ Y → insert x Y = B := by
      intro Y hY hUY
      obtain ⟨-, hYS⟩ := Finset.mem_filter.1 hY
      exact huniq _ ⟨hYS, Finset.insert_subset_insert _ hUY⟩
    by_cases hzy : z = y
    · subst hzy
      have hin : insert x (insert z U) ∈ S := by rw [Finset.insert_comm, hzB]; exact hBS
      rw [ite_eq_left_of_eq_true _ _ (eq_true hin), sub_self, Nat.cast_eq_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro Y hY hUY
      have hYB := hRsB Y hY hUY
      obtain ⟨hYP, -⟩ := Finset.mem_filter.1 hY
      obtain ⟨hYβ, -⟩ := Finset.mem_powersetCard.1 hYP
      have : z ∈ insert x Y := hYB ▸ hzB ▸ Finset.mem_insert_self z _
      rcases Finset.mem_insert.1 this with h | h
      · exact hxy h.symm
      · exact hyβ Y hYβ h
    · have hnin : insert x (insert y U) ∉ S := by
        intro h
        have := huniq _ ⟨h, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
        have hyB : y ∈ B := this ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        rw [← hzB] at hyB
        rcases Finset.mem_insert.1 hyB with h | h
        · exact hzy h.symm
        · rcases Finset.mem_insert.1 h with h | h
          · exact hxy h.symm
          · exact hyβ U hUβ h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnin), sub_zero, Nat.cast_eq_one, Finset.card_eq_one]
      have hzx : z ≠ x := fun h => hzW (h ▸ Finset.mem_insert_self x U)
      have hzU : z ∉ U := fun h => hzW (Finset.mem_insert_of_mem h)
      refine ⟨insert z U, ?_⟩
      ext Y
      simp only [hRs, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hYP, hYS⟩, hUY⟩
        obtain ⟨hYβ, -⟩ := Finset.mem_powersetCard.1 hYP
        have hYB := hRsB Y (Finset.mem_filter.2 ⟨hYP, hYS⟩) hUY
        have hx' : x ∉ insert z U := by
          simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hzx, hxβ U hUβ⟩
        rw [← Finset.erase_insert (hxβ Y hYβ), hYB, ← hzB, Finset.insert_comm,
          Finset.erase_insert hx']
      · rintro rfl
        refine ⟨⟨Finset.mem_powersetCard.2 ⟨Finset.insert_subset ((hmemβ z).2 ⟨hzx, hzy⟩) hUβ,
          ?_⟩, ?_⟩, Finset.subset_insert _ _⟩
        · rw [Finset.card_insert_of_notMem hzU, hUc]; omega
        · rw [Finset.insert_comm, hzB]; exact hBS
  -- (F3) unions of pairs are in D
  have hF3 : ∀ U ∈ β.powersetCard (m - 1), sng σ U = 0 → insert x (insert y U) ∈ S := by
    intro U hU hs0
    obtain ⟨hUβ, hUc⟩ := Finset.mem_powersetCard.1 hU
    have hUinv : ∀ u ∈ U, σ u ∈ U := by
      intro u hu
      by_contra h
      have : u ∈ U.filter (fun z => σ z ∉ U) := Finset.mem_filter.2 ⟨hu, h⟩
      rw [sng, Finset.card_eq_zero] at hs0
      rw [hs0] at this
      exact Finset.notMem_empty _ this
    have hWc : (insert x U).card = m := by
      rw [Finset.card_insert_of_notMem (hxβ U hUβ), hUc]; omega
    have hWinv : ∀ w ∈ insert x U, σ w ∈ insert x U := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | h
      · rw [hσx]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hUinv w h)
    obtain ⟨B, ⟨hBS, hWB⟩, huniq⟩ := hblock _ hWc
    obtain ⟨z, hzW, hzB⟩ := Finset.exists_eq_insert_iff.2 ⟨hWB, by rw [hBc B hBS, hWc]⟩
    have hBσ : B.map σ.toEmbedding = B := by
      apply huniq _ ⟨hinv B hBS, ?_⟩
      intro w hw
      refine Finset.mem_map.2 ⟨σ w, hWB (hWinv w hw), ?_⟩
      simp [hσ]
    have hσz : σ z ∈ B := by
      rw [← hBσ]; exact Finset.mem_map_of_mem _ (hzB ▸ Finset.mem_insert_self z _)
    rw [← hzB] at hσz
    rcases Finset.mem_insert.1 hσz with h | h
    · rcases hfix z h with h' | h'
      · exact absurd (h' ▸ Finset.mem_insert_self x U) hzW
      · rw [Finset.insert_comm, ← h', hzB]; exact hBS
    · exact absurd (hσ z ▸ hWinv _ h) hzW
  -- the sums
  set A := ∑ U ∈ β.powersetCard (m - 1), w1 (sng σ U) with hA
  set Bv := ∑ V ∈ β.powersetCard (m - 1 - 1), w2 (sng σ V) with hBv
  set Ds := ∑ U ∈ D, w1 (sng σ U) with hDs
  set N0 := (((β.powersetCard (m - 1)).filter (fun U => sng σ U = 0)).card : ℚ) with hN0
  have hm1 : m - 1 = m - 1 := rfl
  -- (1) R = A - Ds
  have e1 : (((β.powersetCard m).filter (fun Y => insert x Y ∈ S ∧ sng σ Y = m)).card : ℚ) =
      A - Ds := by
    have h := sum_erase_eq β Rs (j := m) (by omega) (fun Y hY => (Finset.mem_filter.1 hY).1)
      (fun V => w1 (sng σ V))
    rw [Finset.sum_congr rfl (fun Y hY => hloc1 Y (Finset.mem_filter.1 hY).1),
      Finset.sum_boole, hRs, Finset.filter_filter] at h
    rw [h, Finset.sum_congr rfl (fun U hU => by rw [hF2 U hU]), hA, hDs, hD,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    split_ifs <;> ring
  -- (2) Bv = Ds - c0 N0
  have e2 : Bv = Ds - c0 * N0 := by
    have h := sum_erase_eq β D (j := m - 1) (by omega) (fun U hU => (Finset.mem_filter.1 hU).1)
      (fun V => w2 (sng σ V))
    have hR : ∑ V ∈ β.powersetCard (m - 1 - 1), ((D.filter (fun X => V ⊆ X)).card : ℚ) *
        w2 (sng σ V) = Bv := by
      rw [hBv]
      refine Finset.sum_congr rfl (fun V hV => ?_)
      rw [hF1 V hV, Nat.cast_one, one_mul]
    rw [hR, Finset.sum_congr rfl (fun U hU => hloc2 U (Finset.mem_filter.1 hU).1),
      Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul] at h
    have hcnt : ((((β.powersetCard (m - 1)).filter
        (fun U => insert x (insert y U) ∈ S)).filter (fun U => sng σ U = 0)).card : ℚ) = N0 := by
      rw [hN0, Finset.filter_filter]
      congr 2
      apply Finset.filter_congr
      intro U hU
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨hF3 U hU h, h⟩
    rw [← h, hDs, hD, hcnt]
    ring
  -- (3) T = (m + 1) A
  have e3 : ((((β.powersetCard m).filter (fun Y => sng σ Y = m)).card : ℚ)) =
      ((m : ℚ) + 1) * A := by
    have h := sum_erase_eq β (β.powersetCard m) (j := m) (by omega) (fun Y hY => hY)
      (fun V => w1 (sng σ V))
    rw [Finset.sum_congr rfl hloc1, Finset.sum_boole] at h
    rw [h, hA, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun U hU => ?_)
    rw [card_supersets β (by omega) hU, hβc]
    congr 1
    rw [show 2 * m - (m - 1) = m + 1 by omega]
    push_cast; ring
  -- (4) (m + 2) Bv = A - c0 N0
  have e4 : ((m : ℚ) + 2) * Bv = A - c0 * N0 := by
    have h := sum_erase_eq β (β.powersetCard (m - 1)) (j := m - 1) (by omega) (fun U hU => hU)
      (fun V => w2 (sng σ V))
    rw [Finset.sum_congr rfl hloc2, Finset.sum_sub_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h
    have hR4 : ((m : ℚ) + 2) * Bv = ∑ V ∈ β.powersetCard (m - 1 - 1),
        ((((β.powersetCard (m - 1)).filter (fun X => V ⊆ X)).card : ℚ)) * w2 (sng σ V) := by
      rw [hBv, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun V hV => ?_)
      rw [card_supersets β (by omega) hV, hβc]
      congr 1
      rw [show 2 * m - (m - 1 - 1) = m + 2 by omega]
      push_cast; ring
    rw [hR4, ← h, hA, hN0]
    ring
  rw [e1, e3]
  linear_combination ((m : ℚ) + 2) * e2 - e4

end Core

section Counts

variable {α : Type*} [DecidableEq α] [LinearOrder α] {σ : Equiv.Perm α}

/-- Half of a `σ`-invariant set: the points smaller than their partner. -/
lemma half_props (hσ : ∀ z, σ (σ z) = z) {β : Finset α} (hβσ : ∀ z ∈ β, σ z ∈ β)
    (hβf : ∀ z ∈ β, σ z ≠ z) :
    (∀ z ∈ β, (z ∈ β.filter (fun z => z < σ z) ↔ σ z ∉ β.filter (fun z => z < σ z))) ∧
      2 * (β.filter (fun z => z < σ z)).card = β.card := by
  set H := β.filter (fun z => z < σ z) with hH
  have key : ∀ z ∈ β, (z ∈ H ↔ σ z ∉ H) := by
    intro z hz
    simp only [hH, Finset.mem_filter, hσ, not_and, not_lt]
    constructor
    · rintro ⟨-, h⟩ -; exact h.le
    · intro h
      refine ⟨hz, lt_of_le_of_ne (h (hβσ z hz)) (fun h' => hβf z hz h'.symm)⟩
  refine ⟨key, ?_⟩
  have hdisj : Disjoint H (H.map σ.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz'
    have hwβ := (Finset.mem_filter.1 hw).1
    exact (key w hwβ).1 hw hz
  have hunion : H ∪ H.map σ.toEmbedding = β := by
    ext z
    simp only [Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact (Finset.mem_filter.1 h).1
      · exact hβσ w (Finset.mem_filter.1 hw).1
    · intro hz
      by_cases h : z ∈ H
      · exact Or.inl h
      · right
        refine ⟨σ z, ?_, hσ z⟩
        by_contra h'
        exact h ((key z hz).2 h')
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  ring

/-- Unions of `j` pairs: there are `C(n, j)` of them, `n` the number of pairs. -/
theorem card_unions_of_pairs (hσ : ∀ z, σ (σ z) = z) {β : Finset α}
    (hβσ : ∀ z ∈ β, σ z ∈ β) (hβf : ∀ z ∈ β, σ z ≠ z) (j : ℕ) :
    ((β.powersetCard (2 * j)).filter (fun U => sng σ U = 0)).card =
      (β.filter (fun z => z < σ z)).card.choose j := by
  obtain ⟨key, -⟩ := half_props hσ hβσ hβf
  set H := β.filter (fun z => z < σ z) with hH
  have hHβ : H ⊆ β := Finset.filter_subset _ _
  have hdisj : ∀ Hs ⊆ H, Disjoint Hs (Hs.map σ.toEmbedding) := by
    intro Hs hHs
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz'
    exact (key w (hHβ (hHs hw))).1 (hHs hw) (hHs hz)
  have hsng0 : ∀ U : Finset α, sng σ U = 0 ↔ ∀ u ∈ U, σ u ∈ U := by
    intro U
    rw [sng, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  rw [← Finset.card_powersetCard j H]
  symm
  apply Finset.card_bij (fun Hs _ => Hs ∪ Hs.map σ.toEmbedding)
  · intro Hs hHs
    obtain ⟨hHsH, hHsc⟩ := Finset.mem_powersetCard.1 hHs
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · apply Finset.union_subset (hHsH.trans hHβ)
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
      exact hβσ w (hHβ (hHsH hw))
    · rw [Finset.card_union_of_disjoint (hdisj Hs hHsH), Finset.card_map, hHsc]; ring
    · rw [hsng0]
      intro u hu
      rcases Finset.mem_union.1 hu with h | h
      · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ h)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 h
        simp only [Equiv.toEmbedding_apply, hσ]
        exact Finset.mem_union_left _ hw
  · intro A hA B hB h
    have hA' := (Finset.mem_powersetCard.1 hA).1
    have hB' := (Finset.mem_powersetCard.1 hB).1
    have hrec : ∀ Hs ⊆ H, (Hs ∪ Hs.map σ.toEmbedding).filter (fun z => z ∈ H) = Hs := by
      intro Hs hHs
      ext z
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨h | ⟨w, hw, rfl⟩, hz⟩
        · exact h
        · exact absurd hz ((key w (hHβ (hHs hw))).1 (hHs hw))
      · intro h; exact ⟨Or.inl h, hHs h⟩
    rw [← hrec A hA', ← hrec B hB', h]
  · intro U hU
    obtain ⟨hU1, hU0⟩ := Finset.mem_filter.1 hU
    obtain ⟨hUβ, hUc⟩ := Finset.mem_powersetCard.1 hU1
    have hinv := (hsng0 U).1 hU0
    set Hs := U.filter (fun z => z ∈ H) with hHs
    have hHsH : Hs ⊆ H := fun z hz => (Finset.mem_filter.1 hz).2
    have hU : Hs ∪ Hs.map σ.toEmbedding = U := by
      ext z
      simp only [hHs, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Equiv.toEmbedding_apply]
      constructor
      · rintro (⟨h, -⟩ | ⟨w, ⟨hw, -⟩, rfl⟩)
        · exact h
        · exact hinv w hw
      · intro hz
        by_cases h : z ∈ H
        · exact Or.inl ⟨hz, h⟩
        · right
          refine ⟨σ z, ⟨hinv z hz, ?_⟩, hσ z⟩
          by_contra h'
          exact h ((key z (hUβ hz)).2 h')
    refine ⟨Hs, Finset.mem_powersetCard.2 ⟨hHsH, ?_⟩, hU⟩
    have := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint (hdisj Hs hHsH), Finset.card_map, hUc] at this
    omega

/-- Sets meeting every pair exactly once: there are `2 ^ n` of them. -/
theorem card_transversals (hσ : ∀ z, σ (σ z) = z) {β : Finset α}
    (hβσ : ∀ z ∈ β, σ z ∈ β) (hβf : ∀ z ∈ β, σ z ≠ z) :
    ((β.powersetCard (β.filter (fun z => z < σ z)).card).filter
      (fun Y => sng σ Y = (β.filter (fun z => z < σ z)).card)).card =
      2 ^ (β.filter (fun z => z < σ z)).card := by
  obtain ⟨key, -⟩ := half_props hσ hβσ hβf
  set H := β.filter (fun z => z < σ z) with hH
  have hHβ : H ⊆ β := Finset.filter_subset _ _
  have hsngf : ∀ Y : Finset α, sng σ Y = Y.card ↔ ∀ u ∈ Y, σ u ∉ Y := by
    intro Y; rw [sng]; exact Finset.card_filter_eq_iff
  have hdisj : ∀ Hs ⊆ H, Disjoint Hs ((H \ Hs).map σ.toEmbedding) := by
    intro Hs hHs
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz'
    have hwH := (Finset.mem_sdiff.1 hw).1
    exact (key w (hHβ hwH)).1 hwH (hHs hz)
  have hrec : ∀ Hs ⊆ H, (Hs ∪ (H \ Hs).map σ.toEmbedding).filter (fun z => z ∈ H) = Hs := by
    intro Hs hHs
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨h | ⟨w, hw, rfl⟩, hz⟩
      · exact h
      · have hwH := (Finset.mem_sdiff.1 hw).1
        exact absurd hz ((key w (hHβ hwH)).1 hwH)
    · intro h; exact ⟨Or.inl h, hHs h⟩
  rw [← Finset.card_powerset H]
  symm
  apply Finset.card_bij (fun Hs _ => Hs ∪ (H \ Hs).map σ.toEmbedding)
  · intro Hs hHs
    have hHsH := Finset.mem_powerset.1 hHs
    have hc : (Hs ∪ (H \ Hs).map σ.toEmbedding).card = H.card := by
      rw [Finset.card_union_of_disjoint (hdisj Hs hHsH), Finset.card_map,
        Finset.card_sdiff_of_subset hHsH]
      have := Finset.card_le_card hHsH
      omega
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, hc⟩, ?_⟩
    · apply Finset.union_subset (hHsH.trans hHβ)
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
      exact hβσ w (hHβ (Finset.mem_sdiff.1 hw).1)
    · rw [← hc, hsngf]
      intro u hu h
      rcases Finset.mem_union.1 hu with hu' | hu'
      · rcases Finset.mem_union.1 h with h' | h'
        · exact (key u (hHβ (hHsH hu'))).1 (hHsH hu') (hHsH h')
        · obtain ⟨w, hw, hwu⟩ := Finset.mem_map.1 h'
          simp only [Equiv.toEmbedding_apply] at hwu
          have : w = u := by rw [← hσ w, hwu, hσ]
          exact (Finset.mem_sdiff.1 hw).2 (this ▸ hu')
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu'
        simp only [Equiv.toEmbedding_apply, hσ] at h
        have hwH := (Finset.mem_sdiff.1 hw).1
        rcases Finset.mem_union.1 h with h' | h'
        · exact (Finset.mem_sdiff.1 hw).2 h'
        · obtain ⟨v, hv, hvw⟩ := Finset.mem_map.1 h'
          simp only [Equiv.toEmbedding_apply] at hvw
          have hvH := (Finset.mem_sdiff.1 hv).1
          exact (key v (hHβ hvH)).1 hvH (hvw ▸ hwH)
  · intro A hA B hB h
    rw [← hrec A (Finset.mem_powerset.1 hA), ← hrec B (Finset.mem_powerset.1 hB), h]
  · intro Y hY
    obtain ⟨hY1, hYs⟩ := Finset.mem_filter.1 hY
    obtain ⟨hYβ, hYc⟩ := Finset.mem_powersetCard.1 hY1
    have htr := (hsngf Y).1 (hYc ▸ hYs)
    set Hs := Y.filter (fun z => z ∈ H) with hHs
    have hHsH : Hs ⊆ H := fun z hz => (Finset.mem_filter.1 hz).2
    refine ⟨Hs, Finset.mem_powerset.2 hHsH, ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases h : z ∈ H
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, h⟩)
      · apply Finset.mem_union_right
        have hσz : σ z ∈ H := by
          by_contra h'
          exact h ((key z (hYβ hz)).2 h')
        refine Finset.mem_map.2 ⟨σ z, Finset.mem_sdiff.2 ⟨hσz, fun h' => ?_⟩, hσ z⟩
        exact htr z hz (Finset.mem_filter.1 h').1
    · rw [Finset.card_union_of_disjoint (hdisj Hs hHsH), Finset.card_map,
        Finset.card_sdiff_of_subset hHsH, hYc]
      have := Finset.card_le_card hHsH
      omega

end Counts

/-- `2 ^ m < (m + 1) C(m, ⌊m/2⌋)` for `m ≥ 3`. -/
lemma two_pow_lt_central (m : ℕ) (hm : 3 ≤ m) : 2 ^ m < (m + 1) * m.choose (m / 2) := by
  have h1 : m ≤ m.choose (m / 2) := by
    have := Nat.choose_le_middle 1 m
    rwa [Nat.choose_one_right] at this
  have h2 : ∑ i ∈ Finset.range m, m.choose (i + 1) ≤ m * m.choose (m / 2) := by
    have := Finset.sum_le_card_nsmul (Finset.range m) (fun i => m.choose (i + 1))
      (m.choose (m / 2)) (fun i _ => Nat.choose_le_middle _ _)
    rwa [Finset.card_range, smul_eq_mul] at this
  have h3 := Nat.sum_range_choose m
  rw [Finset.sum_range_succ', Nat.choose_zero_right] at h3
  rw [add_one_mul]
  omega

section Matching

variable {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}

/-- **Proposition 12.3, general form.** Let `S` be an `S(k-1, k, 2k)` and `σ` a fixed-point-free
involution of its points. If `F` is in the image of the local operator (weights `w` with
`s w(s-1) + (k-s) w(s+1) = F s` for `s ≡ k mod 2`), the blocks of `S` sum `F ∘ sng` to
`1/(k+1)` of the sum over all `k`-sets. -/
theorem matching_identity (hσ : ∀ z, σ (σ z) = z) (hσf : ∀ z, σ z ≠ z) {k : ℕ} (hk : 1 ≤ k)
    (hα : Fintype.card α = 2 * k) {S : Finset (Finset α)} (hS : IsSteiner S (k - 1) k)
    (F w : ℕ → ℚ)
    (hw : ∀ s, s ≤ k → s % 2 = k % 2 →
      (s : ℚ) * w (s - 1) + ((k - s : ℕ) : ℚ) * w (s + 1) = F s) :
    ((k : ℚ) + 1) * ∑ B ∈ S, F (sng σ B) =
      ∑ B ∈ (Finset.univ : Finset α).powersetCard k, F (sng σ B) := by
  have hloc : ∀ B : Finset α, B.card = k → ∑ z ∈ B, w (sng σ (B.erase z)) = F (sng σ B) := by
    intro B hBc
    rw [sum_erase_sng hσ (fun z _ => hσf z) w, hBc]
    have h1 : sng σ B ≤ B.card := Finset.card_filter_le _ _
    have h2 := two_dvd_card_sub_sng hσ (X := B) (fun z _ => hσf z)
    rw [hBc] at h1 h2
    exact hw _ h1 (by omega)
  have hSsub : ∀ B ∈ S, B ∈ (Finset.univ : Finset α).powersetCard k := fun B hB =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS.1 B hB⟩
  have e1 := sum_erase_eq Finset.univ S hk hSsub (fun V => w (sng σ V))
  rw [Finset.sum_congr rfl (fun B hB => hloc B (hS.1 B hB))] at e1
  have e2 := sum_erase_eq Finset.univ ((Finset.univ : Finset α).powersetCard k) hk
    (fun B hB => hB) (fun V => w (sng σ V))
  rw [Finset.sum_congr rfl (fun B hB => hloc B (Finset.mem_powersetCard.1 hB).2)] at e2
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun U hU => ?_)
  rw [card_supersets _ hk hU, Finset.card_univ, hα]
  have h1 : (S.filter (fun B => U ⊆ B)).card = 1 := by
    obtain ⟨-, hUc⟩ := Finset.mem_powersetCard.1 hU
    obtain ⟨B, ⟨hBS, hUB⟩, huniq⟩ := hS.2 U hUc
    rw [Finset.card_eq_one]
    refine ⟨B, ?_⟩
    ext B'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => huniq B' h, fun h => h ▸ ⟨hBS, hUB⟩⟩
  rw [h1, show 2 * k - (k - 1) = k + 1 by omega]
  push_cast; ring

end Matching

section Coloring

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {col : Finset α → κ} {k : ℕ}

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

end Coloring

/-- **Corollary 12.2, with explicit weights.** Let `k` be even and let `w1`, `w2` satisfy the
local identities of `two_fixed_count` for `m = k - 1` with `c0 = 1`. Then no symmetry `(g, γ)`
of a coloring with property `P(k)` has `g ^ 2 = 1` and exactly two fixed points. -/
theorem no_involution_two_fixed {k : ℕ} (hk : 4 ≤ k) (hke : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1)
    (h2 : (Finset.univ.filter (fun x => g x = x)).card = 2)
    (w1 w2 : ℕ → ℚ)
    (hw1 : ∀ s, s ≤ k - 1 → s % 2 = 1 →
      (s : ℚ) * w1 (s - 1) + ((k - 1 - s : ℕ) : ℚ) * w1 (s + 1) = if s = k - 1 then 1 else 0)
    (hw2 : ∀ s, 2 ≤ s → s ≤ k - 1 - 1 → s % 2 = 0 →
      (s : ℚ) * w2 (s - 1) + ((k - 1 - 1 - s : ℕ) : ℚ) * w2 (s + 1) = w1 s)
    (hc0 : ((k - 1 - 1 : ℕ) : ℚ) * w2 1 = w1 0 - 1) : False := by
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  have hgg : ∀ x, g (g x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, ← pow_two, hg, Equiv.Perm.one_apply]
  set F := Finset.univ.filter (fun x => g x = x) with hF
  have hsupp : g.support.card + F.card = 2 * k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (fun x => g x = x)
    rw [Finset.card_univ, hα] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hs, add_comm]
    convert this using 2
  -- a fixed color, through an invariant (k+1)-set with one fixed point
  obtain ⟨I1, hI1, hI1nf, hI1c⟩ := exists_invariant_cycles (g := g) Nat.prime_two hg
    (i := k / 2) (by omega)
  obtain ⟨F1, hF1F, hF1c⟩ := Finset.exists_subset_card_eq (s := F) (n := 1) (by omega)
  have hfix_of_F : ∀ {T : Finset (Fin (2 * k))}, T ⊆ F → ∀ x ∈ T, g x = x :=
    fun hT x hx => (Finset.mem_filter.1 (hT hx)).2
  have hI1F : Disjoint I1 F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    exact hI1nf x hx (Finset.mem_filter.1 hxF).2
  have hfc := fixedColors_card_del hκ (by omega) hinj hsym
    (map_union_fixed hI1 (hfix_of_F hF1F))
    (by rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hF1F hI1F)]; omega)
  have hK1 : (I1 ∪ F1).filter (fun x => g x = x) = F1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hfx⟩
      · exact absurd hfx (hI1nf x hx)
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hfix_of_F hF1F x hx⟩
  rw [hK1, hF1c] at hfc
  obtain ⟨i0, hi0⟩ : (Finset.univ.filter (fun i => γ i = i)).Nonempty := by
    rw [← Finset.card_pos, hfc]; omega
  have hi0' : γ i0 = i0 := (Finset.mem_filter.1 hi0).2
  -- the color class of i0 and the two fixed points
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hw1 hw2 hc0
  have hS := color_class_steiner hα hκ hinj (by omega) i0
  simp only [Nat.add_sub_cancel] at hS
  have hinv : ∀ B ∈ Finset.univ.filter (fun B : Finset (Fin (2 * (m + 1))) =>
      B.card = m + 1 ∧ colExt c B = i0), B.map g.toEmbedding ∈ Finset.univ.filter
      (fun B : Finset (Fin (2 * (m + 1))) => B.card = m + 1 ∧ colExt c B = i0) := by
    intro B hB
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.card_map, hBc], ?_⟩
    rw [hsym B hBc, hBi, hi0']
  obtain ⟨x, y, hxy, hFxy⟩ := Finset.card_eq_two.1 h2
  have hmemF : ∀ z, g z = z ↔ z = x ∨ z = y := by
    intro z
    have : z ∈ F ↔ g z = z := by simp [hF]
    rw [← this, hFxy]; simp
  have hcount := two_fixed_count hgg hxy (fun z hz => (hmemF z).1 hz) ((hmemF x).2 (Or.inl rfl))
    ((hmemF y).2 (Or.inr rfl)) (m := m) (by omega) (by omega)
    (by rw [hα]; ring) hS hinv w1 w2 1 hw1 hw2 hc0
  -- the counts T = 2 ^ m and N0 = C(m, (m-1)/2)
  set β := Finset.univ.filter (fun z : Fin (2 * (m + 1)) => z ≠ x ∧ z ≠ y) with hβ
  have hβσ : ∀ z ∈ β, g z ∈ β := by
    intro z hz
    simp only [hβ, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    constructor
    · intro h
      have := congrArg g h
      rw [hgg, (hmemF x).2 (Or.inl rfl)] at this
      exact hz.1 this
    · intro h
      have := congrArg g h
      rw [hgg, (hmemF y).2 (Or.inr rfl)] at this
      exact hz.2 this
  have hβf : ∀ z ∈ β, g z ≠ z := by
    intro z hz h
    simp only [hβ, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases (hmemF z).1 h with h' | h'
    · exact hz.1 h'
    · exact hz.2 h'
  have hβc : β.card = 2 * m := by
    have : β = (Finset.univ.erase x).erase y := by
      ext z; simp [hβ, and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hxy]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hα]
    omega
  have hH := (half_props hgg hβσ hβf).2
  rw [hβc] at hH
  have hHm : (β.filter (fun z => z < g z)).card = m := by omega
  have hT := card_transversals hgg hβσ hβf
  rw [hHm] at hT
  have hN := card_unions_of_pairs hgg hβσ hβf ((m - 1) / 2)
  rw [hHm, show 2 * ((m - 1) / 2) = m - 1 by omega, show (m - 1) / 2 = m / 2 by omega] at hN
  rw [hT, hN] at hcount
  have hlt := two_pow_lt_central m (by omega)
  have hlt' : ((2 : ℚ) ^ m) < ((m : ℚ) + 1) * (m.choose (m / 2) : ℚ) := by exact_mod_cast hlt
  have hR : (0 : ℚ) ≤ ((m : ℚ) + 2) * (((β.powersetCard m).filter
      (fun Y => insert x Y ∈ Finset.univ.filter (fun B : Finset (Fin (2 * (m + 1))) =>
        B.card = m + 1 ∧ colExt c B = i0) ∧ sng g Y = m)).card : ℚ) := by positivity
  push_cast at hcount
  linarith

/-- **Corollary 12.4, with explicit weights.** Let `k` be even and `w` weights with
`s w(s-1) + (k-s) w(s+1) = [s = k] + [s = 0]` for even `s ≤ k` (this needs `k ≡ 2 mod 4`). A
symmetry `(g, γ)` of a coloring with `P(k)` with `g` a fixed-point-free involution fixes `f`
colors with `(k + 1) C(k, k/2) ≤ f (2^k + C(k, k/2))`. -/
theorem fpf_involution_fixed_colors {k : ℕ} (hk : 2 ≤ k) (hke : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hfpf : ∀ x, g x ≠ x)
    (w : ℕ → ℚ)
    (hw : ∀ s, s ≤ k → s % 2 = 0 →
      (s : ℚ) * w (s - 1) + ((k - s : ℕ) : ℚ) * w (s + 1) =
        (if s = k then 1 else 0) + (if s = 0 then 1 else 0)) :
    (k + 1) * k.choose (k / 2) ≤
      (Finset.univ.filter (fun i => γ i = i)).card * (2 ^ k + k.choose (k / 2)) := by
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  have hgg : ∀ x, g (g x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, ← pow_two, hg, Equiv.Perm.one_apply]
  set P := (Finset.univ : Finset (Fin (2 * k))).powersetCard k with hP
  -- the global counts
  have hH := (half_props hgg (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hfpf z)).2
  rw [Finset.card_univ, hα] at hH
  have hHk : ((Finset.univ : Finset (Fin (2 * k))).filter (fun z => z < g z)).card = k := by
    omega
  have hT := card_transversals hgg (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hfpf z)
  rw [hHk] at hT
  have hN := card_unions_of_pairs hgg (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hfpf z) (k / 2)
  rw [hHk, show 2 * (k / 2) = k by omega] at hN
  have hsplit : ∀ X : Finset (Finset (Fin (2 * k))),
      ∑ B ∈ X, ((if sng g B = k then 1 else 0) + (if sng g B = 0 then 1 else 0) : ℚ) =
        ((X.filter (fun B => sng g B = k)).card : ℚ) +
          ((X.filter (fun B => sng g B = 0)).card : ℚ) := by
    intro X
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  -- each color class
  have hclass : ∀ i, (k + 1) * ((Finset.univ.filter (fun B : Finset (Fin (2 * k)) =>
      B.card = k ∧ colExt c B = i)).filter (fun B => sng g B = 0)).card ≤
      2 ^ k + k.choose (k / 2) := by
    intro i
    have hS := color_class_steiner hα hκ hinj (by omega) i
    have h := matching_identity hgg hfpf (by omega) hα hS _ w (fun s hs h => hw s hs (by omega))
    rw [hsplit, hsplit, hT, hN] at h
    have h' : ((k + 1) * (((Finset.univ.filter (fun B : Finset (Fin (2 * k)) =>
        B.card = k ∧ colExt c B = i)).filter (fun B => sng g B = k)).card +
        ((Finset.univ.filter (fun B : Finset (Fin (2 * k)) =>
        B.card = k ∧ colExt c B = i)).filter (fun B => sng g B = 0)).card) : ℕ) =
        2 ^ k + k.choose (k / 2) := by
      exact_mod_cast h
    rw [← h', mul_add]
    omega
  -- unions of pairs have fixed colors
  have hfixcol : ∀ B ∈ P.filter (fun B => sng g B = 0), γ (colExt c B) = colExt c B := by
    intro B hB
    obtain ⟨hBP, hB0⟩ := Finset.mem_filter.1 hB
    have hBc := (Finset.mem_powersetCard.1 hBP).2
    have hinv : ∀ u ∈ B, g u ∈ B := by
      intro u hu
      by_contra h
      have : u ∈ B.filter (fun z => g z ∉ B) := Finset.mem_filter.2 ⟨hu, h⟩
      rw [sng, Finset.card_eq_zero] at hB0
      rw [hB0] at this
      exact Finset.notMem_empty _ this
    have hmap : B.map g.toEmbedding = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
        exact hinv u hu
      · rw [Finset.card_map]
    rw [← hsym B hBc, hmap]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := colExt c) (s := P.filter (fun B => sng g B = 0))
    (t := Finset.univ.filter (fun i => γ i = i)) (by
      intro B hB
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hfixcol B hB⟩))
  rw [hN] at hfib
  calc (k + 1) * k.choose (k / 2)
      = ∑ i ∈ Finset.univ.filter (fun i => γ i = i),
          (k + 1) * ((P.filter (fun B => sng g B = 0)).filter (fun B => colExt c B = i)).card := by
        rw [← Finset.mul_sum, ← hfib]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => γ i = i), (2 ^ k + k.choose (k / 2)) := by
        apply Finset.sum_le_sum
        intro i _
        calc (k + 1) * ((P.filter (fun B => sng g B = 0)).filter (fun B => colExt c B = i)).card
            = (k + 1) * ((Finset.univ.filter (fun B : Finset (Fin (2 * k)) =>
              B.card = k ∧ colExt c B = i)).filter (fun B => sng g B = 0)).card := by
              congr 2
              ext B
              simp only [hP, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and, Finset.mem_univ]
              tauto
          _ ≤ 2 ^ k + k.choose (k / 2) := hclass i
    _ = (Finset.univ.filter (fun i => γ i = i)).card * (2 ^ k + k.choose (k / 2)) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **Corollary 12.4 at k = 18.** A fixed-point-free involutory symmetry of a coloring with
`P(18)` fixes at least three colors. -/
theorem fpf_involution_fixed_colors_k18
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) (hg : g ^ 2 = 1) (hfpf : ∀ x, g x ≠ x) :
    3 ≤ (Finset.univ.filter (fun i => γ i = i)).card := by
  have h := fpf_involution_fixed_colors (by norm_num) (by norm_num) c hc g γ hsym hg hfpf
    (fun s => (-1 : ℚ) ^ (s / 2) / (18 * ((8 : ℕ).choose (s / 2) : ℚ)))
    (by
      intro s hs hev
      interval_cases s <;> first | omega | norm_num [Nat.choose])
  have hC : (18 : ℕ).choose (18 / 2) = 48620 := by decide +kernel
  rw [hC] at h
  omega

/-- Weights for `m = 17` (`k = 18`). -/
def w1_17 : ℕ → ℚ
  | 0 => (32768 / 109395 : ℚ)
  | 2 => (-2048 / 109395 : ℚ)
  | 4 => (1024 / 255255 : ℚ)
  | 6 => (-256 / 153153 : ℚ)
  | 8 => (128 / 109395 : ℚ)
  | 10 => (-16 / 12155 : ℚ)
  | 12 => (8 / 3315 : ℚ)
  | 14 => (-2 / 255 : ℚ)
  | 16 => (1 / 17 : ℚ)
  | _ => 0

/-- Weights for `m = 17` (`k = 18`). -/
def w2_17 : ℕ → ℚ
  | 1 => (-76627 / 1750320 : ℚ)
  | 3 => (20081 / 4084080 : ℚ)
  | 5 => (-3197 / 2450448 : ℚ)
  | 7 => (7543 / 12252240 : ℚ)
  | 9 => (-639 / 1361360 : ℚ)
  | 11 => (209 / 371280 : ℚ)
  | 13 => (-31 / 28560 : ℚ)
  | 15 => (1 / 272 : ℚ)
  | _ => 0


/-- **Corollary 12.2 at k = 18.** No involutory symmetry of a coloring with `P(18)` has exactly
two fixed points. (Corollary 10.4 gives this too.) -/
theorem no_involution_two_fixed_k18
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) (hg : g ^ 2 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 2 := fun h2 =>
  no_involution_two_fixed (by norm_num) (by norm_num) c hc g γ hsym hg h2 w1_17 w2_17
    (by intro s hs hodd; interval_cases s <;> first | omega | norm_num [w1_17])
    (by intro s hs1 hs2 hev; interval_cases s <;> first | omega | norm_num [w1_17, w2_17])
    (by norm_num [w1_17, w2_17])

/-- Weights for `m = 21` (`k = 22`). -/
def w1_21 : ℕ → ℚ
  | 0 => (262144 / 969969 : ℚ)
  | 2 => (-65536 / 4849845 : ℚ)
  | 4 => (32768 / 14549535 : ℚ)
  | 6 => (-2048 / 2909907 : ℚ)
  | 8 => (1024 / 2909907 : ℚ)
  | 10 => (-256 / 969969 : ℚ)
  | 12 => (128 / 440895 : ℚ)
  | 14 => (-16 / 33915 : ℚ)
  | 16 => (8 / 6783 : ℚ)
  | 18 => (-2 / 399 : ℚ)
  | 20 => (1 / 21 : ℚ)
  | _ => 0

/-- Weights for `m = 21` (`k = 22`). -/
def w2_21 : ℕ → ℚ
  | 1 => (-141565 / 3879876 : ℚ)
  | 3 => (192251 / 58198140 : ℚ)
  | 5 => (-53161 / 77597520 : ℚ)
  | 7 => (56647 / 232792560 : ℚ)
  | 9 => (-15469 / 116396280 : ℚ)
  | 11 => (161 / 1511640 : ℚ)
  | 13 => (-67 / 542640 : ℚ)
  | 15 => (341 / 1627920 : ℚ)
  | 17 => (-13 / 23940 : ℚ)
  | 19 => (1 / 420 : ℚ)
  | _ => 0


/-- **Corollary 12.2 at k = 22.** No involutory symmetry of a coloring with `P(22)` has
exactly two fixed points. -/
theorem no_involution_two_fixed_k22
    (c : {s : Finset (Fin (2 * 22)) // s.card = 22} → Fin (22 + 1))
    (hc : ∀ A : Finset (Fin (2 * 22)), A.card = 22 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 22)) // s.card = 22} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (22 + 1))))
    (g : Equiv.Perm (Fin (2 * 22))) (γ : Fin (22 + 1) → Fin (22 + 1))
    (hsym : IsSymm (colExt c) 22 g γ) (hg : g ^ 2 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 2 := fun h2 =>
  no_involution_two_fixed (by norm_num) (by norm_num) c hc g γ hsym hg h2 w1_21 w2_21
    (by intro s hs hodd; interval_cases s <;> first | omega | norm_num [w1_21])
    (by intro s hs1 hs2 hev; interval_cases s <;> first | omega | norm_num [w1_21, w2_21])
    (by norm_num [w1_21, w2_21])

/-- Weights for `m = 29` (`k = 30`). -/
def w1_29 : ℕ → ℚ
  | 0 => (33554432 / 145422675 : ℚ)
  | 2 => (-8388608 / 1017958725 : ℚ)
  | 4 => (4194304 / 4411154475 : ℚ)
  | 6 => (-524288 / 2646692685 : ℚ)
  | 8 => (262144 / 4159088505 : ℚ)
  | 10 => (-65536 / 2310604725 : ℚ)
  | 12 => (32768 / 1890494775 : ℚ)
  | 14 => (-2048 / 145422675 : ℚ)
  | 16 => (1024 / 67863915 : ℚ)
  | 18 => (-256 / 11975985 : ℚ)
  | 20 => (128 / 3151575 : ℚ)
  | 22 => (-16 / 150075 : ℚ)
  | 24 => (8 / 19575 : ℚ)
  | 26 => (-2 / 783 : ℚ)
  | 28 => (1 / 29 : ℚ)
  | _ => 0

/-- Weights for `m = 29` (`k = 30`). -/
def w2_29 : ℕ → ℚ
  | 1 => (-111868243 / 4071834900 : ℚ)
  | 3 => (31697009 / 17644617900 : ℚ)
  | 5 => (-5500541 / 21173541480 : ℚ)
  | 7 => (14404471 / 232908956280 : ℚ)
  | 9 => (-1396607 / 64696932300 : ℚ)
  | 11 => (6065531 / 582272390700 : ℚ)
  | 13 => (-15673457 / 2329089562800 : ℚ)
  | 15 => (888703 / 155272637520 : ℚ)
  | 17 => (-43663 / 6850263420 : ℚ)
  | 19 => (16829 / 1802700900 : ℚ)
  | 21 => (-21947 / 1201800600 : ℚ)
  | 23 => (701 / 14250600 : ℚ)
  | 25 => (-55 / 285012 : ℚ)
  | 27 => (1 / 812 : ℚ)
  | _ => 0


/-- **Corollary 12.2 at k = 30.** No involutory symmetry of a coloring with `P(30)` has
exactly two fixed points. -/
theorem no_involution_two_fixed_k30
    (c : {s : Finset (Fin (2 * 30)) // s.card = 30} → Fin (30 + 1))
    (hc : ∀ A : Finset (Fin (2 * 30)), A.card = 30 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 30)) // s.card = 30} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (30 + 1))))
    (g : Equiv.Perm (Fin (2 * 30))) (γ : Fin (30 + 1) → Fin (30 + 1))
    (hsym : IsSymm (colExt c) 30 g γ) (hg : g ^ 2 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 2 := fun h2 =>
  no_involution_two_fixed (by norm_num) (by norm_num) c hc g γ hsym hg h2 w1_29 w2_29
    (by intro s hs hodd; interval_cases s <;> first | omega | norm_num [w1_29])
    (by intro s hs1 hs2 hev; interval_cases s <;> first | omega | norm_num [w1_29, w2_29])
    (by norm_num [w1_29, w2_29])

/-- Weights for `m = 45` (`k = 46`). -/
def w1_45 : ℕ → ℚ
  | 0 => (2199023255552 / 11835556670925 : ℚ)
  | 2 => (-549755813888 / 130191123380175 : ℚ)
  | 4 => (274877906944 / 911337863661225 : ℚ)
  | 6 => (-34359738368 / 911337863661225 : ℚ)
  | 8 => (17179869184 / 2473631344223325 : ℚ)
  | 10 => (-4294967296 / 2473631344223325 : ℚ)
  | 12 => (2147483648 / 3822884804708775 : ℚ)
  | 14 => (-67108864 / 294068061900675 : ℚ)
  | 16 => (33554432 / 294068061900675 : ℚ)
  | 18 => (-8388608 / 121086849017925 : ℚ)
  | 20 => (4194304 / 82848896696475 : ℚ)
  | 22 => (-524288 / 11835556670925 : ℚ)
  | 24 => (262144 / 5660483625225 : ℚ)
  | 26 => (-65536 / 1132096725045 : ℚ)
  | 28 => (32768 / 377365575015 : ℚ)
  | 30 => (-2048 / 13012606035 : ℚ)
  | 32 => (1024 / 2938330395 : ℚ)
  | 34 => (-256 / 267120945 : ℚ)
  | 36 => (128 / 38160135 : ℚ)
  | 38 => (-16 / 1031355 : ℚ)
  | 40 => (8 / 79335 : ℚ)
  | 42 => (-2 / 1935 : ℚ)
  | 44 => (1 / 45 : ℚ)
  | _ => 0

/-- Weights for `m = 45` (`k = 46`). -/
def w2_45 : ℕ → ℚ
  | 1 => (-9636533415373 / 520764493520700 : ℚ)
  | 3 => (2845673929199 / 3645351454644900 : ℚ)
  | 5 => (-514159204451 / 7290702909289800 : ℚ)
  | 7 => (1405038659881 / 138523355276506200 : ℚ)
  | 9 => (-142753286177 / 69261677638253100 : ℚ)
  | 11 => (653636888741 / 1177448519850302700 : ℚ)
  | 13 => (-138119571179 / 724583704523263200 : ℚ)
  | 15 => (8420560741 / 103511957789037600 : ℚ)
  | 17 => (-7682363237 / 181145926130815800 : ℚ)
  | 19 => (62866590349 / 2354897039700605400 : ℚ)
  | 21 => (-94842742507 / 4709794079401210800 : ℚ)
  | 23 => (3711279181 / 204773655626139600 : ℚ)
  | 25 => (-79587379 / 4095473112522792 : ℚ)
  | 27 => (169647113 / 6825788520871320 : ℚ)
  | 29 => (-113777 / 2988851021728 : ℚ)
  | 31 => (2135981 / 30370582962720 : ℚ)
  | 33 => (-200581 / 1265440956780 : ℚ)
  | 35 => (98947 / 223313110020 : ℚ)
  | 37 => (-19007 / 12070978920 : ℚ)
  | 39 => (361 / 48870360 : ℚ)
  | 41 => (-29 / 595980 : ℚ)
  | 43 => (1 / 1980 : ℚ)
  | _ => 0

/-- **Corollary 12.2 at k = 46.** No involutory symmetry of a coloring with `P(46)` has
exactly two fixed points. -/
theorem no_involution_two_fixed_k46
    (c : {s : Finset (Fin (2 * 46)) // s.card = 46} → Fin (46 + 1))
    (hc : ∀ A : Finset (Fin (2 * 46)), A.card = 46 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 46)) // s.card = 46} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (46 + 1))))
    (g : Equiv.Perm (Fin (2 * 46))) (γ : Fin (46 + 1) → Fin (46 + 1))
    (hsym : IsSymm (colExt c) 46 g γ) (hg : g ^ 2 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 2 := fun h2 =>
  no_involution_two_fixed (by norm_num) (by norm_num) c hc g γ hsym hg h2 w1_45 w2_45
    (by intro s hs hodd; interval_cases s <;> first | omega | norm_num [w1_45])
    (by intro s hs1 hs2 hev; interval_cases s <;> first | omega | norm_num [w1_45, w2_45])
    (by norm_num [w1_45, w2_45])

/-- **Proposition 11.1(1) for involutions.** Every involutory symmetry `g ≠ 1` of a coloring with
`P(18)` is fixed-point-free. Two to sixteen fixed points are excluded by Corollary 10.4, and
seventeen or more by Section 14 (`fixed_points_steiner`). -/
theorem involution_fpf_k18
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) : ∀ x, g x ≠ x := by
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * 18)) = 2 * 18 := Fintype.card_fin _
  have hκ : Fintype.card (Fin (18 + 1)) = 18 + 1 := Fintype.card_fin _
  set e := (Finset.univ.filter (fun x => g x = x)).card with he
  have hsupp : g.support.card + e = 2 * 18 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * 18))))
      (fun x => g x = x)
    rw [Finset.card_univ, hα] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hs, he, add_comm]
    convert this using 2
  obtain ⟨n, hn⟩ := card_support_eq_mul Nat.prime_two hg
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : g.support.card = 0 := by rw [hn]; simp; omega
    rw [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at this
    exact hg1 this
  -- e = 0, or Corollary 10.4, or Section 14
  suffices he0 : e = 0 by
    intro x hx
    have : x ∈ Finset.univ.filter (fun x => g x = x) := by simp [hx]
    have := Finset.card_pos.2 ⟨x, this⟩
    omega
  by_contra he0
  by_cases hlow : e + 2 ≤ 18
  · have := involution_fixed_points (k := 18) ⟨9, rfl⟩ c hc g γ hsym hg (by omega) hlow
    omega
  · -- at least 17 fixed points: one transposition and s = 16
    obtain ⟨I1, hI1, hI1nf, hI1c⟩ := exists_invariant_cycles (g := g) Nat.prime_two hg
      (i := 1) (by omega)
    have h1 := (fixed_points_steiner hα hκ hinj hsym hI1 hI1nf (s := 16) (by omega) (by omega)
      (by omega)).1
    -- then e = 32: two transpositions and s = 14
    obtain ⟨I2, hI2, hI2nf, hI2c⟩ := exists_invariant_cycles (g := g) Nat.prime_two hg
      (i := 2) (by omega)
    have h2 := (fixed_points_steiner hα hκ hinj hsym hI2 hI2nf (s := 14) (by omega) (by omega)
      (by omega)).1
    omega

end Erdos835
