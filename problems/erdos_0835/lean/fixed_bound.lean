module

public import problems.erdos_0835.lean.color_fixing

/-!
# Erdős #835: number of fixed points of a symmetry

* `isSymm_pow`: powers of a symmetry are symmetries.
* `fixed_points_le`: a symmetry `g ≠ 1` of a coloring with property `P(k)` fixes at most `k`
  points, and if it fixes exactly `k` points then `k = q` or `k = 2q` for a prime `q`.
* `fixed_points_le_k16`, `fixed_points_le_k18`: at most 15, resp. 17, fixed points
  (Corollary 6.2 and Proposition 11.1(1) of the notes).
* `no_symmetry_large_prime`: a symmetry of prime order `q > k + 1` is trivial.
* `prime_order_k16`: at `k = 16` the prime orders of symmetries are among 2, 3, 5, 7, 17.

The proof applies Section 14 (`fixed_points_steiner`) to a power of prime order.
-/

@[expose] public section

namespace Erdos835

open Finset

section General

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {col : Finset α → κ} {k : ℕ} {g : Equiv.Perm α} {γ : κ → κ}

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
/-- Powers of a symmetry are symmetries. -/
lemma isSymm_pow (hsym : IsSymm col k g γ) (n : ℕ) : IsSymm col k (g ^ n) (γ^[n]) := by
  intro A hA
  rw [← iterate_map_perm]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hsym _ (by rw [iterate_map_perm, Finset.card_map, hA]), ih]

/-- A symmetry of prime order fixes at most `k` points; exactly `k` only if `k = q` or
`k = 2q`. -/
theorem fixed_points_le_prime (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1)
    (hg1 : g ≠ 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≤ k ∧
      ((Finset.univ.filter (fun x => g x = x)).card = k → k = q ∨ k = 2 * q) := by
  set e := (Finset.univ.filter (fun x => g x = x)).card with he
  have hsupp : g.support.card + e = 2 * k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun x => g x = x)
    rw [Finset.card_univ, hα] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hs, he, add_comm]
    convert this using 2
  obtain ⟨m, hm⟩ := card_support_eq_mul hq hg
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : g.support.card = 0 := by rw [hm]; simp; omega
    rw [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at this
    exact hg1 this
  have hq2 := hq.two_le
  have hmq : q ≤ m * q := Nat.le_mul_of_pos_left q hm1
  have hek : e ≤ k := by
    by_contra h
    have h1 := (fixed_points_steiner hα hκ hinj hsym (I := ∅) (by simp) (by simp) (s := k)
      (by simp) (by omega) (by omega)).1
    omega
  refine ⟨hek, fun hek' => ?_⟩
  by_cases hqk : q = k
  · exact Or.inl hqk.symm
  · right
    obtain ⟨I, hI, hInf, hIc⟩ := exists_invariant_cycles hq hg (i := 1) (by omega)
    have h1 := (fixed_points_steiner hα hκ hinj hsym hI hInf (s := k - q) (by omega)
      (by omega) (by omega)).1
    omega

/-- A symmetry of prime order `q > k + 1` fixes every color, so it is trivial
(Proposition 2). -/
theorem no_symmetry_large_prime (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hk : 2 ≤ k) (hinj : ExtInj col k) (hsym : IsSymm col k g γ) {q : ℕ} (hq : q.Prime)
    (hqk : k + 1 < q) (hg : g ^ q = 1) : g = 1 := by
  -- γ^[q] fixes every color, since every color occurs
  have hγq : ∀ i, γ^[q] i = i := by
    intro i
    obtain ⟨W, hW⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
      (n := k - 1) (by rw [Finset.card_univ, hα]; omega)
    obtain ⟨y, hyW, hyi⟩ := ext_surj hα hκ hinj (W := W) (by omega) i
    have h := isSymm_pow hsym q (insert y W) (by rw [Finset.card_insert_of_notMem hyW]; omega)
    rw [hg, hyi] at h
    rw [← h, ← hyi]
    congr 1
    ext x; simp [Equiv.Perm.one_def]
  have hq1 : 1 ≤ q := hq.one_lt.le
  let γp : Equiv.Perm κ :=
    { toFun := γ
      invFun := γ^[q - 1]
      left_inv := fun i => by
        show γ^[q - 1] (γ i) = i
        rw [← Function.iterate_succ_apply γ (q - 1) i, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hq1, hγq]
      right_inv := fun i => by
        show γ (γ^[q - 1] i) = i
        rw [← Function.iterate_succ_apply' γ (q - 1) i, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hq1, hγq] }
  have hγp : γp ^ q = 1 := by
    ext i
    rw [Equiv.Perm.coe_pow]
    exact hγq i
  obtain ⟨n, hn⟩ := card_support_eq_mul hq hγp
  have hle : γp.support.card ≤ k + 1 := hκ ▸ Finset.card_le_univ _
  have hn0 : n = 0 := by
    by_contra h
    have : q ≤ n * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero h)
    omega
  rw [hn0, zero_mul, Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at hn
  have hγid : ∀ i, γ i = i := fun i => by
    have := congrArg (fun p : Equiv.Perm κ => p i) hn
    exact this
  by_contra hg1
  have hfix : ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = col A := fun A hA => by
    rw [hsym A hA, hγid]
  obtain ⟨-, hqk', -⟩ := color_fixing_prime hα hκ hk hinj hfix hq hg hg1
  have := Nat.le_of_dvd (by omega) hqk'
  omega

end General

/-- A symmetry `g ≠ 1` of a coloring with property `P(k)` fixes at most `k` points, and exactly
`k` only if `k = q` or `k = 2q` for a prime `q`. -/
theorem fixed_points_le {k : ℕ}
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg1 : g ≠ 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≤ k ∧
      ((Finset.univ.filter (fun x => g x = x)).card = k →
        ∃ q, q.Prime ∧ (k = q ∨ k = 2 * q)) := by
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  have hord : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hord
  have hord0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  set n := orderOf g / p with hn
  have hho : orderOf (g ^ n) = p := orderOf_pow_orderOf_div hord0 hpd
  have hhp : (g ^ n) ^ p = 1 := by rw [← hho]; exact pow_orderOf_eq_one _
  have hh1 : g ^ n ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hho
    exact hp.one_lt.ne hho
  obtain ⟨hle, heq⟩ := fixed_points_le_prime hα hκ hinj (isSymm_pow hsym n) hp hhp hh1
  have hsub : Finset.univ.filter (fun x => g x = x) ⊆
      Finset.univ.filter (fun x => (g ^ n) x = x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx n
  have hcard := Finset.card_le_card hsub
  refine ⟨hcard.trans hle, fun h => ⟨p, hp, heq (by omega)⟩⟩

/-- At `k = 16` a symmetry `g ≠ 1` fixes at most 15 points. -/
theorem fixed_points_le_k16
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) (hg1 : g ≠ 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≤ 15 := by
  obtain ⟨hle, heq⟩ := fixed_points_le c hc g γ hsym hg1
  by_contra h
  obtain ⟨q, hq, h16 | h16⟩ := heq (by omega)
  · exact absurd (h16 ▸ hq) (by norm_num)
  · have : q = 8 := by omega
    exact absurd (this ▸ hq) (by norm_num)

/-- At `k = 18` a symmetry `g ≠ 1` fixes at most 17 points. -/
theorem fixed_points_le_k18
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) (hg1 : g ≠ 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≤ 17 := by
  obtain ⟨hle, heq⟩ := fixed_points_le c hc g γ hsym hg1
  by_contra h
  obtain ⟨q, hq, h18 | h18⟩ := heq (by omega)
  · exact absurd (h18 ▸ hq) (by norm_num)
  · have : q = 9 := by omega
    exact absurd (this ▸ hq) (by norm_num)

/-- **Corollary 6.2, prime orders.** A symmetry `g ≠ 1` of prime order `q` of a coloring with
`P(16)` has `q ∈ {2, 3, 5, 7, 17}`. -/
theorem prime_order_k16
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16))) (γ : Fin (16 + 1) → Fin (16 + 1))
    (hsym : IsSymm (colExt c) 16 g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 17 := by
  by_cases hbig : 16 + 1 < q
  · exact absurd (no_symmetry_large_prime (Fintype.card_fin _) (Fintype.card_fin _) (by norm_num)
      (extInj_of_property hc) hsym hq hbig hg) hg1
  · have h11 : q ≠ 11 := fun h => hg1 (no_symmetry_order_eleven c hc g γ hsym (h ▸ hg))
    have h13 : q ≠ 13 := fun h => hg1 (no_symmetry_order_thirteen c hc g γ hsym (h ▸ hg))
    have hq2 := hq.two_le
    interval_cases q <;> first | omega | (exfalso; norm_num at hq)

end Erdos835
