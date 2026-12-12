module

public import problems.erdos_0835.lean.types
public import problems.erdos_0835.lean.complement

/-!
# Erdős #835: an involutory symmetry cannot have exactly two fixed points (`k ≡ 0 (mod 4)`)

Let `g` be an involutory symmetry with exactly two fixed points `x, y` and `τ = g (x y)`, a
fixed-point-free involution. A transversal `B` of `τ` satisfies `g B = (x y) Bᶜ`; with complement
invariance the sets `Bᶜ` and `(x y) Bᶜ` get the same color if `B` has a `γ`-fixed color, but they
share `k - 1` points. So no transversal has a fixed color, while unions of pairs of `τ` are
`g`-invariant. Proposition 12.3 on the class of such a color then reads `0 ≤ -(2^k - C(k, k/2))`
for `k ≡ 0 (mod 4)`, a contradiction.

* `no_involution_two_fixed_mod4`: no involutory symmetry has exactly two fixed points, `4 ∣ k`.
* `no_involution_two_fixed_even`: the same for every even `k ≥ 6`.
* `no_involution_mod4`: for `4 ∣ k`, `k ≥ 8`, the only symmetry with `g ^ 2 = 1` is `1`.
* `involution_fpf_even`, `no_dihedral_even`: no residue condition modulo 8 any more.
* `no_involution_k16`: at `k = 16` every symmetry with `g ^ 2 = 1` is trivial.
-/

@[expose] public section

namespace Erdos835

section TwoFixedMod4

/-- Two `k`-sets of the same color that differ by a swap of a point inside with a point outside
contradict the extension property. -/
lemma swap_adjacent_false {k : ℕ}
    {c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1)}
    (hinj : ExtInj (colExt c) k) {A : Finset (Fin (2 * k))} (hA : A.card = k) {x y : Fin (2 * k)}
    (hx : x ∈ A) (hy : y ∉ A) (hxy : x ≠ y)
    (h : colExt c (A.map (Equiv.swap x y).toEmbedding) = colExt c A) : False := by
  have hU : (A.erase x).card + 1 = k := by
    rw [Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  have hmap : A.map (Equiv.swap x y).toEmbedding = insert y (A.erase x) := by
    ext z
    rw [Finset.mem_map_equiv, Equiv.symm_swap]
    by_cases hzx : z = x
    · subst hzx
      simp [hxy, hy]
    by_cases hzy : z = y
    · subst hzy
      simp [hx]
    simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx, hzy]
  rw [hmap] at h
  have h' : colExt c (insert y (A.erase x)) = colExt c (insert x (A.erase x)) := by
    rw [Finset.insert_erase hx]; exact h
  exact hxy (hinj _ hU y x (fun h => hy (Finset.mem_of_mem_erase h)) (Finset.notMem_erase x A) h').symm

/-- **Theorem 2 of the note, `k ≡ 0 (mod 4)`.** No involutory symmetry has exactly two fixed
points. -/
theorem no_involution_two_fixed_mod4 {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 2 := by
  intro h2
  have hkev : k % 2 = 0 := by omega
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  have hgg : ∀ z, g (g z) = z := fun z => by
    rw [← Equiv.Perm.mul_apply, ← pow_two, hg, Equiv.Perm.one_apply]
  obtain ⟨x, y, hxy, hxyeq⟩ := Finset.card_eq_two.1 h2
  have hfix : ∀ z, g z = z ↔ z = x ∨ z = y := fun z => by
    have : z ∈ Finset.univ.filter (fun x => g x = x) ↔ z ∈ ({x, y} : Finset _) := by rw [hxyeq]
    simpa using this
  have hgx : g x = x := (hfix x).2 (Or.inl rfl)
  have hgy : g y = y := (hfix y).2 (Or.inr rfl)
  -- the fixed-point-free involution `τ`
  set s : Equiv.Perm (Fin (2 * k)) := Equiv.swap x y with hsdef
  set τ : Equiv.Perm (Fin (2 * k)) := g * s with hτdef
  have hτapp : ∀ z, τ z = g (s z) := fun z => rfl
  have hgs : ∀ z, g (s z) = s (g z) := by
    intro z
    by_cases hzx : z = x
    · subst hzx; rw [hsdef, Equiv.swap_apply_left, hgy, hgx, Equiv.swap_apply_left]
    by_cases hzy : z = y
    · subst hzy; rw [hsdef, Equiv.swap_apply_right, hgx, hgy, Equiv.swap_apply_right]
    have h1 : g z ≠ x := fun h => hzx (by rw [← hgg z, h, hgx])
    have h2 : g z ≠ y := fun h => hzy (by rw [← hgg z, h, hgy])
    rw [hsdef, Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτ : ∀ z, τ (τ z) = z := by
    intro z
    rw [hτapp, hτapp, hgs, hgg, hsdef, Equiv.swap_apply_self]
  have hτf : ∀ z, τ z ≠ z := by
    intro z
    rw [hτapp]
    by_cases hzx : z = x
    · subst hzx; rw [hsdef, Equiv.swap_apply_left, hgy]; exact Ne.symm hxy
    by_cases hzy : z = y
    · subst hzy; rw [hsdef, Equiv.swap_apply_right, hgx]; exact hxy
    rw [hsdef, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    intro h
    rcases (hfix z).1 h with h | h
    · exact hzx h
    · exact hzy h
  have hτx : τ x = y := by rw [hτapp, hsdef, Equiv.swap_apply_left, hgy]
  -- counts for the matching `τ`
  have hH := (half_props hτ (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hτf z)).2
  rw [Finset.card_univ, hα] at hH
  have hHk : ((Finset.univ : Finset (Fin (2 * k))).filter (fun z => z < τ z)).card = k := by
    omega
  have hN := card_unions_of_pairs hτ (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hτf z) (k / 2)
  rw [hHk, show 2 * (k / 2) = k by omega] at hN
  have hT := card_transversals hτ (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => hτf z)
  rw [hHk] at hT
  -- a union of pairs of `τ` is `g`-invariant, so its color is fixed
  have hfixU : ∀ B : Finset (Fin (2 * k)), B.card = k → sng τ B = 0 →
      γ (colExt c B) = colExt c B := by
    intro B hBc hB0
    have hclosed : ∀ u ∈ B, τ u ∈ B := by
      intro u hu
      by_contra h
      have : u ∈ B.filter (fun z => τ z ∉ B) := Finset.mem_filter.2 ⟨hu, h⟩
      rw [sng, Finset.card_eq_zero] at hB0
      rw [hB0] at this
      exact Finset.notMem_empty _ this
    have hginv : ∀ u ∈ B, g u ∈ B := by
      intro u hu
      by_cases hux : u = x
      · rw [hux, hgx]; exact hux ▸ hu
      by_cases huy : u = y
      · rw [huy, hgy]; exact huy ▸ hu
      have := hclosed u hu
      rwa [hτapp, hsdef, Equiv.swap_apply_of_ne_of_ne hux huy] at this
    have hmap : B.map g.toEmbedding = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
        exact hginv u hu
      · rw [Finset.card_map]
    rw [← hsym B hBc, hmap]
  -- there is a union of pairs; its color `i0` is fixed
  obtain ⟨B0, hB0⟩ : ∃ B0 : Finset (Fin (2 * k)), B0 ∈
      ((Finset.univ : Finset (Fin (2 * k))).powersetCard k).filter (fun U => sng τ U = 0) := by
    apply Finset.card_pos.1
    rw [hN]
    exact Nat.choose_pos (by omega)
  obtain ⟨hB0c, hB00⟩ := Finset.mem_filter.1 hB0
  have hB0c' := (Finset.mem_powersetCard.1 hB0c).2
  set i0 := colExt c B0 with hi0
  have hγ : γ i0 = i0 := hfixU B0 hB0c' hB00
  -- no transversal has color `i0`
  have htr : ∀ B : Finset (Fin (2 * k)), B.card = k → sng τ B = k → colExt c B = i0 →
      False := by
    intro B hBc hBk hBi
    have hout : ∀ u ∈ B, τ u ∉ B := by
      have h' : (B.filter (fun z => τ z ∉ B)).card = B.card := by
        rw [hBc]; exact hBk
      exact Finset.card_filter_eq_iff.1 h'
    have hBcc : Bᶜ.card = k := by rw [Finset.card_compl, hα, hBc]; omega
    have hmapτ : B.map τ.toEmbedding = Bᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
        exact Finset.mem_compl.2 (hout u hu)
      · rw [Finset.card_map, hBcc, hBc]
    have hcomp : ∀ w, w ∈ Bᶜ ↔ τ w ∈ B := by
      intro w
      constructor
      · intro hw
        rw [← hmapτ] at hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
        simpa [hτ u] using hu
      · intro hw
        exact Finset.mem_compl.2 (by simpa [hτ w] using hout _ hw)
    have hset : B.map g.toEmbedding = Bᶜ.map s.toEmbedding := by
      ext z
      rw [Finset.mem_map_equiv, Finset.mem_map_equiv, hsdef, Equiv.symm_swap,
        hcomp, hτapp, ← hsdef, (Equiv.symm_apply_eq g).2 (hgg z).symm]
      have : s (s z) = z := by rw [hsdef, Equiv.swap_apply_self]
      rw [this]
    have hc1 : colExt c Bᶜ = i0 := by
      rw [col_compl hkev hα hκ hinj hBc, hBi]
    have hc2 : colExt c (Bᶜ.map s.toEmbedding) = colExt c Bᶜ := by
      rw [← hset, hsym B hBc, hBi, hγ, hc1]
    -- exactly one of `x, y` lies in `B`
    by_cases hxB : x ∈ B
    · have hyB : y ∉ B := by simpa [hτx] using hout x hxB
      refine swap_adjacent_false hinj hBcc (x := y) (y := x) (Finset.mem_compl.2 hyB)
        (by simpa using hxB) hxy.symm ?_
      rw [Equiv.swap_comm]; exact hc2
    · have hyB : y ∈ B := by simpa [hτx] using (hcomp x).1 (Finset.mem_compl.2 hxB)
      exact swap_adjacent_false hinj hBcc (Finset.mem_compl.2 hxB) (by simpa using hyB) hxy hc2
  -- Proposition 12.3 on the class of `i0`
  set S := Finset.univ.filter (fun B : Finset (Fin (2 * k)) => B.card = k ∧ colExt c B = i0)
    with hSdef
  have hS := color_class_steiner hα hκ hinj (by omega) i0
  have hid := matching_identity hτ hτf (by omega) hα hS _ (mweight k)
    (fun s hs h => mweight_spec_even hk hkev s hs (by omega))
  have hneg : (-1 : ℚ) ^ (k / 2 - 1) = -1 := by
    rw [show k / 2 - 1 = 2 * (k / 4 - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hLHS : (0 : ℚ) ≤ ∑ B ∈ S, ((-1 : ℚ) ^ (k / 2 - 1) * (if sng τ B = k then 1 else 0) +
      (if sng τ B = 0 then 1 else 0)) := by
    apply Finset.sum_nonneg
    intro B hB
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    have hnk : sng τ B ≠ k := fun h => htr B hBc h hBi
    simp only [hnk, ite_false, mul_zero, zero_add]
    split_ifs <;> norm_num
  have hRHS : ∑ B ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
      ((-1 : ℚ) ^ (k / 2 - 1) * (if sng τ B = k then 1 else 0) +
        (if sng τ B = 0 then 1 else 0)) =
      (-1 : ℚ) ^ (k / 2 - 1) * (2 : ℚ) ^ k + (k.choose (k / 2) : ℚ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, hT, hN]
    push_cast
    ring
  rw [hRHS] at hid
  have hLHS' : (0 : ℚ) ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin (2 * k)) =>
      B.card = k ∧ colExt c B = i0), ((-1 : ℚ) ^ (k / 2 - 1) * (if sng τ B = k then 1 else 0) +
      (if sng τ B = 0 then 1 else 0)) := hLHS
  rw [hneg] at hid hLHS'
  have hlt := central_lt_two_pow k (by omega)
  have hlt' : ((k.choose (k / 2) : ℕ) : ℚ) < ((2 ^ k : ℕ) : ℚ) := by exact_mod_cast hlt
  push_cast at hlt'
  have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  nlinarith

/-- **Two fixed points, every even `k ≥ 6`.** -/
theorem no_involution_two_fixed_even {k : ℕ} (hk : 6 ≤ k) (hkev : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 2 := by
  by_cases h4 : k % 4 = 2
  · exact no_involution_two_fixed_gen hk h4 c hc g γ hsym hg
  · exact no_involution_two_fixed_mod4 (by omega) (by omega) c hc g γ hsym hg

/-- **Every involutory symmetry is fixed-point-free, every even `k ≥ 6`.** -/
theorem involution_fpf_even {k : ℕ} (hk : 6 ≤ k) (hkev : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) :
    ∀ x, g x ≠ x :=
  involution_fpf_of_ne_two hk hkev c hc g γ hsym hg hg1
    (no_involution_two_fixed_even hk hkev c hc g γ hsym hg)

/-- **No involutory symmetry for `k ≡ 0 (mod 4)`, `k ≥ 8`.** -/
theorem no_involution_mod4 {k : ℕ} (hk : 8 ≤ k) (hk4 : k % 4 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) : g = 1 := by
  by_contra hg1
  exact no_fpf_involution_mod4 (by omega) hk4 c hc g γ hsym hg
    (involution_fpf_even (by omega) (by omega) c hc g γ hsym hg hg1)

/-- **No `D_{k+1}` for every even `k ≥ 6`.** If `k + 1` is prime, no involutory symmetry
normalizes a subgroup of order `k + 1`. -/
theorem no_dihedral_even {k : ℕ} (hk : 6 ≤ k) (hkev : k % 2 = 0)
    (hP : (k + 1).Prime)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g σ : Equiv.Perm (Fin (2 * k))) (δ : Fin (k + 1) → Fin (k + 1))
    (hσs : IsSymm (colExt c) k σ δ) (hg : g ^ (k + 1) = 1) (hg1 : g ≠ 1) (hσ : σ ^ 2 = 1)
    (hσ1 : σ ≠ 1) (hnorm : ∃ j : ℕ, σ * g * σ⁻¹ = g ^ j) : False :=
  no_fpf_involution_normalizing hkev hP g σ hg hg1 hσ
    (involution_fpf_even hk hkev c hc σ δ hσs hσ hσ1) hnorm

/-- **`k = 16`: no nontrivial involutory symmetry.** -/
theorem no_involution_k16
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) (hg : g ^ 2 = 1) : g = 1 :=
  no_involution_mod4 (k := 16) (by norm_num) (by norm_num) c hc g γ hsym hg

end TwoFixedMod4

end Erdos835
