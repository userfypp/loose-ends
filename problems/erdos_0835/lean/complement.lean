module

public import problems.erdos_0835.lean.types
public import problems.erdos_0835.lean.prime_order
public import problems.erdos_0835.lean.color_fixing

/-!
# Erdős #835: complements and fixed-point-free involutions (Section 15)

For even `k`, a coloring with property `P(k)` gives a set and its complement the same color
(Section 1 of the notes). Together with Proposition 12.3 this shows that a fixed-point-free
involutory symmetry fixes every color: a transversal `B` of its transpositions is mapped to its
complement, so its color is fixed, and a class without transversals and without unions of
transpositions contradicts Proposition 12.3. With Proposition 2 this excludes fixed-point-free
involutory symmetries for `k ≡ 0 (mod 4)`.

* `compl_mem_iff`: a family of `k`-subsets of a `2k`-set in which the number of members
  containing a set `R` with `|R| < k` depends only on `|R|` is closed under complement (`k` even).
* `colExt_compl`: complement symmetry of a coloring with `P(k)`, `k` even.
* `mweight_spec_even`: the weights of Proposition 12.3 for every even `k ≥ 4`.
* `fpf_involution_fixes_colors`: a fixed-point-free involutory symmetry fixes every color.
* `no_fpf_involution_mod4`: none exists for `k ≡ 0 (mod 4)`.
* `involution_two_fixed_mod8`: for `k ≡ 0 (mod 8)`, every involutory symmetry `≠ 1` fixes exactly
  two points.
* `symmetry_odd_order_mod8`: for `k ≡ 4 (mod 8)`, every symmetry has odd order.
* `prime_types_k16'`, `prime_types_k18''`: the tables of Corollary 6.2 and Section 11 refined.
-/

@[expose] public section

namespace Erdos835

open Finset

section Complement

/-- Inclusion–exclusion over the subsets of `A` that lie in `B`. -/
lemma sum_subsets_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    ∑ R ∈ A.powerset, (if R ⊆ B then (-1 : ℤ) ^ R.card else 0) =
      if A ∩ B = ∅ then 1 else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_powerset_neg_one_pow_card]
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The alternating count of members containing subsets of a `k`-set `A`. -/
lemma compl_indicator {k : ℕ} (hα : Fintype.card α = 2 * k) (𝓑 : Finset (Finset α))
    (h𝓑 : ∀ B ∈ 𝓑, B.card = k) (ν : ℕ → ℤ)
    (hν : ∀ R : Finset α, R.card < k → ((𝓑.filter (fun B => R ⊆ B)).card : ℤ) = ν R.card)
    {A : Finset α} (hA : A.card = k) :
    (if Aᶜ ∈ 𝓑 then (1 : ℤ) else 0) =
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * (if j < k then (-1) ^ j * ν j else 0)) +
        (-1) ^ k * (if A ∈ 𝓑 then 1 else 0) := by
  -- left side: members disjoint from A
  have hdis : ∀ B ∈ 𝓑, A ∩ B = ∅ ↔ B = Aᶜ := by
    intro B hB
    constructor
    · intro h
      have hsub : B ⊆ Aᶜ := by
        intro x hx
        rw [Finset.mem_compl]
        intro hxA
        have : x ∈ A ∩ B := Finset.mem_inter.2 ⟨hxA, hx⟩
        rw [h] at this
        exact Finset.notMem_empty _ this
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_compl, hα, hA, h𝓑 B hB]
      omega
    · rintro rfl
      exact Finset.inter_compl A
  have hL : (∑ B ∈ 𝓑, (if A ∩ B = ∅ then (1 : ℤ) else 0)) = if Aᶜ ∈ 𝓑 then 1 else 0 := by
    rw [Finset.sum_boole]
    have : 𝓑.filter (fun B => A ∩ B = ∅) = 𝓑.filter (fun B => B = Aᶜ) :=
      Finset.filter_congr (fun B hB => hdis B hB)
    rw [this, Finset.filter_eq']
    split_ifs <;> simp
  -- swap the sums
  have hswap : (∑ B ∈ 𝓑, (if A ∩ B = ∅ then (1 : ℤ) else 0)) =
      ∑ R ∈ A.powerset, (-1 : ℤ) ^ R.card * ((𝓑.filter (fun B => R ⊆ B)).card : ℤ) := by
    simp_rw [← sum_subsets_inter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  -- the term R = A
  have hAA : ((𝓑.filter (fun B => A ⊆ B)).card : ℤ) = if A ∈ 𝓑 then 1 else 0 := by
    have : 𝓑.filter (fun B => A ⊆ B) = 𝓑.filter (fun B => B = A) := by
      refine Finset.filter_congr (fun B hB => ⟨fun h => ?_, fun h => h ▸ subset_rfl⟩)
      exact (Finset.eq_of_subset_of_card_le h (by rw [hA, h𝓑 B hB])).symm
    rw [this, Finset.filter_eq']
    split_ifs <;> simp
  set φ : ℕ → ℤ := fun j => if j < k then (-1) ^ j * ν j else 0 with hφ
  have hsplit : ∑ R ∈ A.powerset, (-1 : ℤ) ^ R.card * ((𝓑.filter (fun B => R ⊆ B)).card : ℤ) =
      (∑ R ∈ A.powerset, φ R.card) + (-1) ^ k * (if A ∈ 𝓑 then 1 else 0) := by
    have h0 : ∑ R ∈ A.powerset, ((-1 : ℤ) ^ R.card * ((𝓑.filter (fun B => R ⊆ B)).card : ℤ) -
        φ R.card) = (-1) ^ k * (if A ∈ 𝓑 then 1 else 0) := by
      rw [Finset.sum_eq_single A]
      · rw [hAA, hA, hφ]
        simp
      · intro R hR hRA
        have hlt : R.card < k := by
          rw [← hA]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.mem_powerset.1 hR, hRA⟩)
        rw [hν R hlt, hφ]
        simp [hlt]
      · intro h
        exact absurd (Finset.mem_powerset_self A) h
    rw [← h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    ring
  rw [← hL, hswap, hsplit, Finset.sum_powerset_apply_card, hA]
  simp only [nsmul_eq_mul, hφ]

/-- **Complement closure.** For even `k`, a family of `k`-subsets of a `2k`-set in which the number
of members containing `R` depends only on `|R|` for `|R| < k` is closed under complement. This
applies to every Steiner system `S(k-1, k, 2k)`. -/
theorem compl_mem_iff {k : ℕ} (hk : k % 2 = 0) (hα : Fintype.card α = 2 * k)
    (𝓑 : Finset (Finset α)) (h𝓑 : ∀ B ∈ 𝓑, B.card = k) (ν : ℕ → ℤ)
    (hν : ∀ R : Finset α, R.card < k → ((𝓑.filter (fun B => R ⊆ B)).card : ℤ) = ν R.card)
    {A : Finset α} (hA : A.card = k) : Aᶜ ∈ 𝓑 ↔ A ∈ 𝓑 := by
  have hAc : Aᶜ.card = k := by rw [Finset.card_compl, hα, hA]; omega
  have h1 := compl_indicator hα 𝓑 h𝓑 ν hν hA
  have h2 := compl_indicator hα 𝓑 h𝓑 ν hν hAc
  rw [compl_compl] at h2
  have hev : ((-1 : ℤ) ^ k) = 1 := (Nat.even_iff.2 hk).neg_one_pow
  rw [hev, one_mul] at h1 h2
  constructor
  · intro h
    by_contra h'
    simp only [h, h', ite_true, ite_false] at h1 h2
    linarith
  · intro h
    by_contra h'
    simp only [h, h', ite_true, ite_false] at h1 h2
    linarith

end Complement

section ColorComplement

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- **Complement symmetry** (Section 1). For even `k`, in a coloring of the `k`-subsets of a
`2k`-set by `k + 1` colors with the extension property, a `k`-set and its complement have the
same color. -/
theorem col_compl {col : Finset α → κ} {k : ℕ} (hk : k % 2 = 0) (hα : Fintype.card α = 2 * k)
    (hκ : Fintype.card κ = k + 1) (hinj : ExtInj col k) {A : Finset α} (hA : A.card = k) :
    col Aᶜ = col A := by
  set 𝓑 := Finset.univ.filter (fun B : Finset α => B.card = k ∧ col B = col A) with h𝓑
  have hmem : ∀ B, B ∈ 𝓑 ↔ B.card = k ∧ col B = col A := by
    intro B; simp [h𝓑]
  have hν : ∀ R : Finset α, R.card < k → ((𝓑.filter (fun B => R ⊆ B)).card : ℤ) =
      (((2 * k - R.card).choose (k - 1 - R.card) / (k - R.card) : ℕ) : ℤ) := by
    intro R hR
    have h := blocks_containing hα hκ hinj (col A) (T := R) (by omega)
    have heq : 𝓑.filter (fun B => R ⊆ B) =
        Finset.univ.filter (fun B : Finset α => B.card = k ∧ col B = col A ∧ R ⊆ B) := by
      ext B; simp [h𝓑, and_assoc]
    rw [heq, Nat.eq_div_of_mul_eq_left (by omega) h]
  have hAc : Aᶜ.card = k := by rw [Finset.card_compl, hα, hA]; omega
  have := (compl_mem_iff hk hα 𝓑 (fun B hB => ((hmem B).1 hB).1)
    (fun j => (((2 * k - j).choose (k - 1 - j) / (k - j) : ℕ) : ℤ)) hν hA).2
    ((hmem A).2 ⟨hA, rfl⟩)
  exact ((hmem _).1 this).2

end ColorComplement

section Involution

/-- The weights `mweight k` for every even `k ≥ 4`: `F(s) = (-1)^(k/2-1) [s = k] + [s = 0]`. -/
theorem mweight_spec_even {k : ℕ} (hk : 4 ≤ k) (hkev : k % 2 = 0) (s : ℕ) (hs : s ≤ k)
    (hev : s % 2 = 0) :
    (s : ℚ) * mweight k (s - 1) + ((k - s : ℕ) : ℚ) * mweight k (s + 1) =
      (-1) ^ (k / 2 - 1) * (if s = k then 1 else 0) + (if s = 0 then 1 else 0) := by
  set n := k / 2 - 1 with hn
  have hkn : k = 2 * n + 2 := by omega
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  obtain ⟨j, rfl⟩ : ∃ j, s = 2 * j := ⟨s / 2, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- s = 0
    simp only [mweight, Nat.zero_sub, Nat.cast_zero, zero_mul, zero_add,
      Nat.sub_zero, show (0 + 1) / 2 = 0 by rfl, Nat.choose_zero_right, pow_zero, Nat.cast_one,
      mul_one, show (0 : ℕ) ≠ k by omega, ite_false, ite_true, mul_zero]
    exact mul_one_div_cancel hk0
  by_cases hjn : j = n + 1
  · -- s = k
    subst hjn
    have h3 : 2 * (n + 1) = k := by omega
    rw [h3]
    have h1 : (k - 1) / 2 = n := by omega
    simp only [mweight, h1, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ← hn,
      Nat.choose_self, Nat.cast_one, mul_one, ite_true, show k ≠ 0 by omega, ite_false]
    field_simp
  · -- 1 ≤ j ≤ n: the two terms cancel
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hin : i + 1 ≤ n := by omega
    have h1 : (2 * (i + 1) - 1) / 2 = i := by omega
    have h2 : (2 * (i + 1) + 1) / 2 = i + 1 := by omega
    have h3 : ((k - 2 * (i + 1) : ℕ) : ℚ) = 2 * ((n : ℚ) - i) := by
      rw [show k - 2 * (i + 1) = 2 * (n - i) by omega]; push_cast [show i ≤ n by omega]; ring
    have key : ((n.choose (i + 1) : ℕ) : ℚ) * ((i : ℚ) + 1) = (n.choose i : ℚ) * ((n : ℚ) - i) := by
      have := Nat.choose_succ_right_eq n i
      have h : ((n.choose (i + 1) * (i + 1) : ℕ) : ℚ) = ((n.choose i * (n - i) : ℕ) : ℚ) := by
        rw [this]
      push_cast [show i ≤ n by omega] at h
      exact h
    have hc0 : (n.choose i : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc1 : (n.choose (i + 1) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hin).ne'
    simp only [mweight, h1, h2, h3, ← hn, show 2 * (i + 1) ≠ k by omega,
      show 2 * (i + 1) ≠ 0 by omega, ite_false, add_zero, mul_zero]
    rw [pow_succ]
    field_simp
    push_cast
    linear_combination (2 : ℚ) * (-1) ^ i * key

/-- `C(k, k/2) < 2^k` for `k ≥ 2`. -/
lemma central_lt_two_pow (k : ℕ) (hk : 2 ≤ k) : k.choose (k / 2) < 2 ^ k := by
  have hsum := Nat.sum_range_choose k
  have hsub : ({0, k / 2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i => k.choose i) hsub
  rw [Finset.sum_pair (show (0 : ℕ) ≠ k / 2 by omega), Nat.choose_zero_right, hsum] at hle
  omega

/-- **Fixed-point-free involutions fix every color.** For even `k ≥ 4`, if `(g, γ)` is a symmetry
of a coloring with `P(k)` and `g` is a fixed-point-free involution, then `γ` fixes every color. -/
theorem fpf_involution_fixes_colors {k : ℕ} (hk : 4 ≤ k) (hkev : k % 2 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hfpf : ∀ x, g x ≠ x) (i : Fin (k + 1)) :
    γ i = i := by
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  have hgg : ∀ x, g (g x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, ← pow_two, hg, Equiv.Perm.one_apply]
  by_contra hγ
  set S := Finset.univ.filter (fun B : Finset (Fin (2 * k)) => B.card = k ∧ colExt c B = i)
    with hSdef
  -- no block of color i is a union of pairs or a transversal
  have hmid : ∀ B ∈ S, sng g B ≠ 0 ∧ sng g B ≠ k := by
    intro B hB
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    constructor
    · intro hB0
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
      have := hsym B hBc
      rw [hmap, hBi] at this
      exact hγ this.symm
    · intro hBk
      have hout : ∀ u ∈ B, g u ∉ B := by
        have h' : (B.filter (fun z => g z ∉ B)).card = B.card := by
          rw [hBc]; exact hBk
        exact Finset.card_filter_eq_iff.1 h'
      have hmap : B.map g.toEmbedding = Bᶜ := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
          exact Finset.mem_compl.2 (hout u hu)
        · rw [Finset.card_map, Finset.card_compl, hα, hBc]; omega
      have h1 := hsym B hBc
      rw [hmap, col_compl hkev hα hκ hinj hBc, hBi] at h1
      exact hγ h1.symm
  -- Proposition 12.3 for the class of i
  have hS := color_class_steiner hα hκ hinj (by omega) i
  have hid := matching_identity hgg hfpf (by omega) hα hS _ (mweight k)
    (fun s hs h => mweight_spec_even hk hkev s hs (by omega))
  have hzero : ∑ B ∈ S, ((-1 : ℚ) ^ (k / 2 - 1) * (if sng g B = k then 1 else 0) +
      (if sng g B = 0 then 1 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro B hB
    simp only [(hmid B hB).1, (hmid B hB).2, ite_false]
    ring
  rw [hzero, mul_zero] at hid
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
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, hT,
    hN] at hid
  have hlt := central_lt_two_pow k (by omega)
  have hlt' : ((k.choose (k / 2) : ℕ) : ℚ) < ((2 ^ k : ℕ) : ℚ) := by exact_mod_cast hlt
  have hpos : (0 : ℚ) < ((k.choose (k / 2) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rcases neg_one_pow_eq_or ℚ (k / 2 - 1) with h | h <;> rw [h] at hid <;> push_cast at hid hlt' <;>
    linarith

/-- **No fixed-point-free involutions for `k ≡ 0 (mod 4)`.** -/
theorem no_fpf_involution_mod4 {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hfpf : ∀ x, g x ≠ x) : False := by
  have hinj := extInj_of_property hc
  have hfix : ∀ A : Finset (Fin (2 * k)), A.card = k → colExt c (A.map g.toEmbedding) = colExt c A := by
    intro A hA
    rw [hsym A hA, fpf_involution_fixes_colors hk (by omega) c hc g γ hsym hg hfpf]
  have hg1 : g ≠ 1 := by
    intro h
    exact hfpf ⟨0, by omega⟩ (by rw [h, Equiv.Perm.one_apply])
  obtain ⟨-, -, h2⟩ := color_fixing_prime (Fintype.card_fin _) (Fintype.card_fin _) (by omega)
    hinj hfix Nat.prime_two hg hg1
  omega

/-- **Involutions for `k ≡ 0 (mod 8)`.** Every involutory symmetry `g ≠ 1` fixes exactly two
points. -/
theorem involution_two_fixed_mod8 {k : ℕ} (hk : 6 ≤ k) (hk8 : k % 8 = 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1) (hg1 : g ≠ 1) :
    (Finset.univ.filter (fun x => g x = x)).card = 2 := by
  have hle := involution_fixed_le_two hk (by omega) c hc g γ hsym hg hg1
  have hsum := card_fixed_add_support (g := g)
  rw [Fintype.card_fin] at hsum
  obtain ⟨m, hm⟩ := card_support_eq_mul Nat.prime_two hg
  have hne : (Finset.univ.filter (fun x => g x = x)).card ≠ 0 := by
    intro h0
    apply no_fpf_involution_mod4 (by omega) (by omega) c hc g γ hsym hg
    intro x hx
    have : x ∈ Finset.univ.filter (fun x => g x = x) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    rw [Finset.card_eq_zero.1 h0] at this
    exact Finset.notMem_empty _ this
  omega

/-- **Odd order for `k ≡ 4 (mod 8)`.** No symmetry is an involution: if `g ^ (2 m) = 1` then
`g ^ m = 1`. So every symmetry has odd order and the symmetry group has odd order. -/
theorem symmetry_odd_order_mod8 {k : ℕ} (hk : 6 ≤ k) (hk8 : k % 8 = 4)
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
    (involution_fpf_all hk (by omega) (by omega) c hc (g ^ m) _ hs h2 h1)

end Involution

section Tables

/-- The types at `k = 16` left after `no_fpf_involution_mod4`: no fixed-point-free involution. -/
def types16' : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 15, 2, 1), (3, 10, 2, 2), (5, 6, 2, 2), (7, 4, 4, 3), (17, 1, 15, 0)]

lemma types16_refine : ∀ x ∈ types16, (x.1 = 2 → x.2.2.1 ≠ 0) → x ∈ types16' := by decide

/-- **Corollary 6.2 with Section 15.** At `k = 16` a symmetry `g ≠ 1` of prime order has its type
`(q, m, e, f)` in `types16'`: every involution has 15 transpositions and 2 fixed points. -/
theorem prime_types_k16'
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    (q, g.support.card / q, (Finset.univ.filter (fun x => g x = x)).card,
      (Finset.univ.filter (fun i => γ i = i)).card) ∈ types16' := by
  refine types16_refine _ (prime_types_k16 c hc g γ hsym hq hg hg1) ?_
  intro hq2 he0
  simp only at hq2 he0
  subst hq2
  apply no_fpf_involution_mod4 (by norm_num) (by norm_num) c hc g γ hsym hg
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at he0
  exact he0 (Finset.mem_univ x) hx

/-- The types at `k = 18` left after Section 15: involutions fix every color. -/
def types18'' : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 18, 0, 19), (3, 11, 3, 1), (3, 12, 0, 1), (3, 12, 0, 4), (3, 12, 0, 7), (5, 7, 1, 4),
   (5, 7, 1, 9), (5, 7, 1, 14), (7, 5, 1, 5), (7, 5, 1, 12), (11, 3, 3, 8), (17, 2, 2, 2),
   (19, 1, 17, 0)]

lemma types18_refine' : ∀ x ∈ types18', (x.1 = 2 → x.2.2.2 = 19) → x ∈ types18'' := by decide

/-- **Section 11, table, with Section 15.** At `k = 18` a symmetry `g ≠ 1` of prime order has its
type `(q, m, e, f)` in `types18''`: an involution is fixed-point-free and fixes all 19 colors. -/
theorem prime_types_k18''
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    (q, g.support.card / q, (Finset.univ.filter (fun x => g x = x)).card,
      (Finset.univ.filter (fun i => γ i = i)).card) ∈ types18'' := by
  refine types18_refine' _ (prime_types_k18' c hc g γ hsym hq hg hg1) ?_
  intro hq2
  simp only at hq2 ⊢
  subst hq2
  have hall := fpf_involution_fixes_colors (by norm_num) (by norm_num) c hc g γ hsym hg
    (involution_fpf_k18 c hc g γ hsym hg hg1)
  rw [Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_univ, Fintype.card_fin]

end Tables

end Erdos835
