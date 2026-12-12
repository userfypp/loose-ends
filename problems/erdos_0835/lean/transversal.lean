module

public import problems.erdos_0835.lean.complement

/-!
# Erdős #835: completing the matching

For k divisible by four every perfect matching has a transversal in every Steiner
system S(k-1,k,2k). Pairing the two fixed points of an involution would make
that transversal meet its image in one point. For any even k ≥ 4, every
union of pairs would have to be a block, contradicting the matching identity.
-/

@[expose] public section

namespace Erdos835

open Finset

/-- Specialize the matching identity to a system with no transversal. -/
lemma no_transversal_count {α : Type*} [Fintype α] [LinearOrder α]
    {k : ℕ} (hk : 4 ≤ k) (hkev : k % 2 = 0) (hα : Fintype.card α = 2 * k)
    {S : Finset (Finset α)} (hS : IsSteiner S (k - 1) k)
    {g : Equiv.Perm α} (hgg : ∀ z, g (g z) = z) (hfpf : ∀ z, g z ≠ z)
    (h : ∀ B ∈ S, ∃ z ∈ B, g z ∈ B) :
    ((k : ℚ) + 1) * (S.filter (fun B => sng g B = 0)).card =
      (-1 : ℚ) ^ (k / 2 - 1) * (2 ^ k : ℕ) + k.choose (k / 2) := by
  have hid := matching_identity hgg hfpf (by omega) hα hS _ (mweight k)
    (fun s hs h => mweight_spec_even hk hkev s hs (by omega))
  have ht : S.filter (fun B => sng g B = k) = ∅ := by
    apply filter_eq_empty_iff.2
    intro B hB he
    obtain ⟨z, hz, hgz⟩ := h B hB
    rw [← hS.1 B hB] at he
    exact (card_filter_eq_iff.1 he z hz) hgz
  -- the global counts
  have hH := (half_props hgg (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hfpf z)).2
  rw [Finset.card_univ, hα] at hH
  have hHk : ((Finset.univ : Finset α).filter (fun z => z < g z)).card = k := by
    omega
  have hT := card_transversals hgg (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hfpf z)
  rw [hHk] at hT
  have hN := card_unions_of_pairs hgg (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hfpf z) (k / 2)
  rw [hHk, show 2 * (k / 2) = k by omega] at hN
  simp only [sum_add_distrib, ← mul_sum, sum_boole, ht, card_empty, Nat.cast_zero,
    mul_zero, zero_add, hT, hN] at hid
  exact hid

/-- A lower bound in the form needed here: every matching has a block transversal. -/
theorem steiner_transversal {α : Type*} [Fintype α] [LinearOrder α]
    {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0) (hα : Fintype.card α = 2 * k)
    {S : Finset (Finset α)} (hS : IsSteiner S (k - 1) k)
    {g : Equiv.Perm α} (hgg : ∀ z, g (g z) = z) (hfpf : ∀ z, g z ≠ z) :
    ∃ B ∈ S, ∀ z ∈ B, g z ∉ B := by
  by_contra! h
  have hid := no_transversal_count hk (by omega) hα hS hgg hfpf h
  have hsign : (-1 : ℚ) ^ (k / 2 - 1) = -1 :=
    (show Odd (k / 2 - 1) from ⟨k / 4 - 1, by omega⟩).neg_one_pow
  rw [hsign] at hid
  have hlt := central_lt_two_pow k (by omega)
  have hlt' : ((k.choose (k / 2) : ℕ) : ℚ) < ((2 ^ k : ℕ) : ℚ) := by exact_mod_cast hlt
  have hp := mul_nonneg (show (0 : ℚ) ≤ k + 1 by positivity)
    (show (0 : ℚ) ≤ (S.filter (fun B => sng g B = 0)).card by positivity)
  rw [hid] at hp
  linarith

/-- A single design is closed under complementation. -/
theorem IsSteiner.complement {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hev : k % 2 = 0) (hα : Fintype.card α = 2 * k)
    {S : Finset (Finset α)} (hS : IsSteiner S (k - 1) k) {B : Finset α}
    (hB : B ∈ S) : Bᶜ ∈ S := by
  apply (compl_mem_iff hev hα S hS.1
    (fun j => (((2*k-j).choose (k-1-j) / (k-j) : ℕ) : ℤ)) _ (hS.1 B hB)).2 hB
  intro T hT
  exact congrArg Nat.cast (Nat.eq_div_of_mul_eq_left (by omega)
    (hS.blocks_through hα (T := T) (by omega)))

/-- In a complement-closed system, blocks meeting in exactly one point are impossible. -/
lemma no_single_intersection {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {S : Finset (Finset α)} (hS : IsSteiner S (k - 1) k)
    {B C : Finset α} (hB : B ∈ S) (hC : Cᶜ ∈ S) {x : α}
    (hx : x ∈ B) (hxC : x ∈ C) (hsub : B.erase x ⊆ Cᶜ) : False := by
  obtain ⟨D, -, hu⟩ := hS.2 (B.erase x) (by rw [Finset.card_erase_of_mem hx, hS.1 B hB])
  have he := (hu B ⟨hB, Finset.erase_subset _ _⟩).trans (hu _ ⟨hC, hsub⟩).symm
  exact (Finset.mem_compl.1 (he ▸ hx : x ∈ Cᶜ)) hxC

/-- The two-fixed-point obstruction holds already for a single design. -/
theorem steiner_no_two_fixed {α : Type*} [Fintype α] [LinearOrder α]
    {k : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) (hα : Fintype.card α = 2 * k)
    {S : Finset (Finset α)} (hS : IsSteiner S (k - 1) k)
    {g : Equiv.Perm α} (hg : g ^ 2 = 1) (hinv : ∀ B ∈ S, B.map g.toEmbedding ∈ S) :
    (univ.filter (fun x => g x = x)).card ≠ 2 := by
  intro h2
  have hgg : ∀ z, g (g z) = z := fun z => by
    rw [← Equiv.Perm.mul_apply, ← pow_two, hg, Equiv.Perm.one_apply]
  obtain ⟨x, y, hxy, hxyeq⟩ := Finset.card_eq_two.1 h2
  have hfix : ∀ z, g z = z ↔ z = x ∨ z = y := fun z => by
    have : z ∈ Finset.univ.filter (fun x => g x = x) ↔ z ∈ ({x, y} : Finset _) := by rw [hxyeq]
    simpa using this
  have hgx : g x = x := (hfix x).2 (Or.inl rfl)
  have hgy : g y = y := (hfix y).2 (Or.inr rfl)
  -- the fixed-point-free involution `τ`
  set τ : Equiv.Perm (α) := g * Equiv.swap x y with hτdef
  have hτapp : ∀ z, τ z = g (Equiv.swap x y z) := fun z => rfl
  have hτ : ∀ z, τ (τ z) = z := by
    intro z
    rw [hτapp, hτapp]
    by_cases hzx : z = x
    · subst hzx; rw [Equiv.swap_apply_left, hgy, Equiv.swap_apply_right, hgx]
    by_cases hzy : z = y
    · subst hzy; rw [Equiv.swap_apply_right, hgx, Equiv.swap_apply_left, hgy]
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have h1 : g z ≠ x := fun h => hzx (by rw [← hgg z, h, hgx])
    have h2 : g z ≠ y := fun h => hzy (by rw [← hgg z, h, hgy])
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hgg]
  have hτf : ∀ z, τ z ≠ z := by
    intro z
    rw [hτapp]
    by_cases hzx : z = x
    · subst hzx; rw [Equiv.swap_apply_left, hgy]; exact Ne.symm hxy
    by_cases hzy : z = y
    · subst hzy; rw [Equiv.swap_apply_right, hgx]; exact hxy
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    intro h
    rcases (hfix z).1 h with h | h
    · exact hzx h
    · exact hzy h
  have hno : ∀ B ∈ S, ∃ z ∈ B, τ z ∈ B := by
    intro B hB
    by_contra! hout
    have hBc := hS.1 B hB
    have he : B.map τ.toEmbedding = Bᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
        exact Finset.mem_compl.2 (hout u hu)
      · rw [Finset.card_map, Finset.card_compl, hα, hBc]; omega
    have hxiff : x ∈ B ↔ y ∉ B := by
      rw [← Finset.mem_compl, ← he, ← show τ.toEmbedding x = y from
        (show τ x = y by rw [hτapp, Equiv.swap_apply_left, hgy])]
      exact (Finset.mem_map' _).symm
    obtain ⟨a, ha, hga, hun⟩ : ∃ a ∈ B, g a = a ∧ ∀ z ∈ B, z ≠ a → τ z = g z := by
      by_cases hx : x ∈ B
      · refine ⟨x, hx, hgx, fun z hz hzx => ?_⟩
        rw [hτapp, Equiv.swap_apply_of_ne_of_ne hzx (show z ≠ y from
          fun hzy => (hxiff.mp hx) (hzy ▸ hz))]
      · have hy : y ∈ B := by by_contra hn; exact hx (hxiff.mpr hn)
        refine ⟨y, hy, hgy, fun z hz hzy => ?_⟩
        rw [hτapp, Equiv.swap_apply_of_ne_of_ne (show z ≠ x from fun hzx => hx (hzx ▸ hz)) hzy]
    apply no_single_intersection hS hB (C := B.map g.toEmbedding) _ ha
    · exact Finset.mem_map.2 ⟨a, ha, hga⟩
    · intro z hz
      obtain ⟨hne, hzB⟩ := Finset.mem_erase.1 hz
      apply Finset.mem_compl.2
      intro hm
      obtain ⟨u, hu, heu⟩ := Finset.mem_map.1 hm
      change g u = z at heu
      have h := hout z hzB
      rw [hun z hzB hne, ← heu, hgg] at h
      exact h hu
    · exact hS.complement hev hα (hinv B hB)
  -- A closed set containing both fixed points is the unique completion
  -- of the set obtained by removing y.
  have hboth : ∀ B : Finset α, B.card = k → (∀ z ∈ B, g z ∈ B) → x ∈ B → y ∈ B → B ∈ S := by
    intro B hc hcl hx hy
    let U := B.erase y
    have hu : U.card = k-1 := by unfold U; rw [card_erase_of_mem hy, hc]
    have hux : x ∈ U := mem_erase.2 ⟨hxy, hx⟩
    have hucl : ∀ z ∈ U, g z ∈ U := by
      intro z hz
      obtain ⟨hne, hzB⟩ := mem_erase.1 hz
      exact mem_erase.2 ⟨fun h => hne (g.injective (h.trans hgy.symm)), hcl z hzB⟩
    obtain ⟨C, ⟨hC, hUC⟩, huniq⟩ := hS.2 U hu
    have hCg : C.map g.toEmbedding = C := by
      apply huniq _ ⟨hinv C hC, ?_⟩
      intro z hz
      exact mem_map.2 ⟨g z, hUC (hucl z hz), hgg z⟩
    obtain ⟨z, hz, he⟩ := exists_eq_insert_iff.2 ⟨hUC, by rw [hS.1 C hC]; omega⟩
    have hgz : g z ∈ C := by
      rw [← hCg]
      exact mem_map.2 ⟨z, by rw [← he]; exact mem_insert_self _ _, rfl⟩
    rw [← he] at hgz hC
    have hfixz : g z = z := (mem_insert.1 hgz).resolve_right
      (fun h => hz (by simpa only [hgg] using hucl (g z) h))
    have hzy := ((hfix z).1 hfixz).resolve_left (fun h => hz (h ▸ hux))
    rw [hzy, show U = B.erase y from rfl, insert_erase hy] at hC
    exact hC
  have hall : S.filter (fun B => sng τ B = 0) =
      ((univ : Finset α).powersetCard k).filter (fun B => sng τ B = 0) := by
    ext B
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨fun h => ⟨hS.1 B h.1, h.2⟩, ?_⟩
    rintro ⟨hc, hs⟩
    refine ⟨?_, hs⟩
    have ht : ∀ z ∈ B, τ z ∈ B := by
      rw [sng, card_eq_zero, filter_eq_empty_iff] at hs
      simpa using hs
    have hcl : ∀ z ∈ B, g z ∈ B := by
      intro z hz
      by_cases hzx : z = x
      · subst z; rwa [hgx]
      by_cases hzy : z = y
      · subst z; rwa [hgy]
      have h := ht z hz
      rwa [hτapp, Equiv.swap_apply_of_ne_of_ne hzx hzy] at h
    by_cases hx : x ∈ B
    · apply hboth B hc hcl hx
      have h := ht x hx
      rwa [hτapp, Equiv.swap_apply_left, hgy] at h
    have hy : y ∉ B := by
      intro hy
      have h := ht y hy
      rw [hτapp, Equiv.swap_apply_right, hgx] at h
      exact hx h
    have hc' : Bᶜ.card = k := by rw [card_compl, hα, hc]; omega
    have hcl' : ∀ z ∈ Bᶜ, g z ∈ Bᶜ := fun z hz => mem_compl.2 fun h =>
      mem_compl.1 hz (by simpa only [hgg] using hcl (g z) h)
    simpa using hS.complement hev hα (hboth Bᶜ hc' hcl' (mem_compl.2 hx) (mem_compl.2 hy))
  have hid := no_transversal_count hk hev hα hS hτ hτf hno
  have hH := (half_props hτ (β := univ) (fun z _ => mem_univ _) (fun z _ => hτf z)).2
  rw [card_univ, hα] at hH
  have hN := card_unions_of_pairs hτ (β := univ) (fun z _ => mem_univ _)
    (fun z _ => hτf z) (k / 2)
  rw [show ((univ : Finset α).filter (fun z => z < τ z)).card = k by omega,
    show 2 * (k/2) = k by omega] at hN
  rw [hall, hN] at hid
  have hlt : (2 : ℚ)^k < k * (k.choose (k/2) : ℚ) := by
    exact_mod_cast two_pow_lt_k_central k hk
  have hp : (0 : ℚ) < 2^k := by positivity
  rcases neg_one_pow_eq_or ℚ (k/2-1) with h | h <;> rw [h] at hid <;>
    push_cast at hid <;> linarith

/-- No involutory symmetry with two fixed points for even k. -/
theorem no_involution_two_fixed_even {k : ℕ} (hk : 4 ≤ k) (hkev : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 2 := by
  intro h2
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  -- exactly one fixed color
  have hsupp : 2 + g.support.card = 2 * k := by
    have := card_fixed_add_support (g := g)
    rw [h2, hα] at this
    exact this
  obtain ⟨K, hK, hKc, hKf, -, -⟩ := exists_invariant_type (g := g) Nat.prime_two hg
    (j := k / 2) (t := 1) (by omega) (by omega)
  have hF := fixedColors_card_del hκ (by omega) hinj hsym hK (by rw [hKc]; omega)
  rw [hKf] at hF
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hF
  have hi : γ i0 = i0 := by
    have : i0 ∈ Finset.univ.filter (fun i => γ i = i) := by rw [hi0]; simp
    exact (Finset.mem_filter.1 this).2
  have hS := color_class_steiner hα hκ hinj (by omega) i0
  apply steiner_no_two_fixed hk (by omega) hα hS hg _ h2
  intro B hB
  obtain ⟨hBc, hBi⟩ := (mem_filter.1 hB).2
  exact mem_filter.2 ⟨mem_univ _, by rw [card_map, hBc], by rw [hsym B hBc, hBi, hi]⟩

/-- Every nonidentity involutory symmetry is fixed-point-free. -/
theorem involution_fpf_even {k : ℕ} (hk : 6 ≤ k) (hkev : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) : ∀ x, g x ≠ x :=
  involution_fpf_of_ne_two hk hkev c hc g γ hsym hg hg1
    (no_involution_two_fixed_even (by omega) hkev c hc g γ hsym hg)

/-- Odd order for k divisible by four. -/
theorem symmetry_odd_order_mod_four {k : ℕ} (hk : 6 ≤ k) (hk4 : k % 4 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) {m : ℕ} (hg : g ^ (2 * m) = 1) : g ^ m = 1 := by
  by_contra h1
  have hs := isSymm_pow hsym m
  have h2 : (g ^ m) ^ 2 = 1 := by rw [← pow_mul, show m * 2 = 2 * m by ring, hg]
  exact no_fpf_involution_mod4 (by omega) (by omega) c hc (g ^ m) _ hs h2
    (involution_fpf_even hk (by omega) c hc (g ^ m) _ hs h2 h1)

/-- No involution normalizing a subgroup of order k+1, including the dihedral case. -/
theorem no_involution_normalizing_even {k : ℕ} (hk : 6 ≤ k) (hkev : k % 2 = 0)
    (hP : (k + 1).Prime)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g σ : Equiv.Perm (Fin (2 * k))) (δ : Fin (k + 1) → Fin (k + 1))
    (hσs : IsSymm (colExt c) k σ δ) (hg : g ^ (k + 1) = 1) (hg1 : g ≠ 1) (hσ : σ ^ 2 = 1)
    (hσ1 : σ ≠ 1) (hnorm : ∃ j : ℕ, σ * g * σ⁻¹ = g ^ j) : False :=
  no_fpf_involution_normalizing (by omega) hP g σ hg hg1 hσ
    (involution_fpf_even hk hkev c hc σ δ hσs hσ hσ1) hnorm

end Erdos835

#print axioms Erdos835.steiner_transversal
#print axioms Erdos835.steiner_no_two_fixed
#print axioms Erdos835.no_involution_two_fixed_even
#print axioms Erdos835.involution_fpf_even
#print axioms Erdos835.symmetry_odd_order_mod_four
#print axioms Erdos835.no_involution_normalizing_even
