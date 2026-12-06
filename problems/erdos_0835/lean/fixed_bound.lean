module

public import problems.erdos_0835.lean.color_fixing

/-!
# Erdős #835: number of fixed points of a symmetry

* `isSymm_pow`: powers of a symmetry are symmetries.
* `fixed_points_le`: a symmetry `g ≠ 1` of a coloring with property `P(k)` fixes at most `k`
  points, and if it fixes exactly `k` points then `k = q` or `k = 2q` for a prime `q`.
* `fixed_points_le_k16`, `fixed_points_le_k18`: at most 15, resp. 17, fixed points
  (Corollary 6.2 and Proposition 11.1(1) of the notes).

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

end Erdos835
