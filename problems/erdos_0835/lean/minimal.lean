module

public import problems.erdos_0835.lean.transversal

/-!
# Erdős #835: prime-order fixed points in a least solution

The fixed-point construction gives a whole coloring, so minimality applies.
Odd numbers of fixed points are bounded by the prime; equality is allowed.
-/

@[expose] public section

namespace Erdos835
open Finset

/-- Adjoining the invariant part gives a smaller coloring on the fixed points.
We label a set by its complement among those points to use the extension lemma. -/
theorem fixed_points_property {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {col : Finset α → κ} {k : ℕ}
    {g : Equiv.Perm α} {γ : κ → κ}
    (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ)
    {I : Finset α} (hI : I.map g.toEmbedding = I) (hInf : ∀ x ∈ I, g x ≠ x)
    {s : ℕ} (hs : I.card + s = k) (hs1 : 1 ≤ s)
    (hse : s + 1 ≤ (univ.filter (fun x => g x = x)).card) : Property s := by
  classical
  obtain ⟨he, hf, -⟩ := fixed_points_steiner hα hκ hinj hsym hI hInf hs hs1 hse
  let e := (equivFinOfCardEq he).symm
  let f : Fin (2 * s) ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hfix (x) : g (f x) = f x := (mem_filter.1 (e x).property).2
  let b := equivFinOfCardEq hf
  let d : κ → Fin (s + 1) := fun i =>
    if h : γ i = i then b ⟨i, mem_filter.2 ⟨mem_univ _, h⟩⟩ else 0
  refine ⟨fun S => d (col (I ∪ S.valᶜ.map f)), ?_⟩
  intro A hA
  apply eq_univ_of_forall
  intro j
  obtain ⟨⟨i, hi⟩, hij⟩ := b.surjective j
  have hd : d i = j := by simpa [d, (mem_filter.1 hi).2] using hij
  have hfA : ∀ z ∈ Aᶜ.map f, g z = z := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_map.1 hz
    exact hfix x
  have hw : (I ∪ Aᶜ.map f).card + 1 = k := by
    rw [card_union_of_disjoint, card_map, card_compl, Fintype.card_fin, hA]
    · omega
    · exact disjoint_left.2 fun z hz hz' => hInf z hz (hfA z hz')
  rw [fixedColors_eq_image_ext hα hκ hinj hsym (map_union_fixed hI hfA) hw] at hi
  obtain ⟨z, hz, hzi⟩ := mem_image.1 hi
  obtain ⟨hz', hgz⟩ := mem_filter.1 hz
  obtain ⟨x, hx⟩ := e.surjective ⟨z, mem_filter.2 ⟨mem_univ _, hgz⟩⟩
  have hfx : f x = z := congrArg Subtype.val hx
  have hxA : x ∈ A := by
    by_contra hn
    exact mem_compl.1 hz' (mem_union_right _ (mem_map.2 ⟨x, mem_compl.2 hn, hfx⟩))
  have her : (A.erase x).card = s := by rw [card_erase_of_mem hxA, hA]; omega
  refine mem_image.2 ⟨⟨A.erase x, her⟩, mem_filter.2 ⟨mem_univ _, erase_ssubset hxA⟩, ?_⟩
  change d (col (I ∪ (A.erase x)ᶜ.map f)) = j
  have hc : (A.erase x)ᶜ = insert x Aᶜ := by
    ext y
    simp
  rw [hc, map_insert, hfx, union_insert, hzi, hd]

/-- Integrality of the block count three levels down excludes k = 2 mod 3. -/
lemma not_two_mod_three {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {col : Finset α → κ} {k : ℕ}
    (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hk : 3 ≤ k) (i : κ) : k % 3 ≠ 2 := by
  intro h
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (n := k - 3) (by rw [card_univ, hα]; omega)
  have hc := blocks_containing hα hκ hinj i (T := T) (by omega)
  rw [show k - T.card = 3 by omega, show 2*k - T.card = k+3 by omega,
    show k-1-T.card = 2 by omega, Nat.choose_two_right, show k+3-1 = k+2 by omega] at hc
  obtain ⟨a, ha⟩ : ∃ a, k = 3*a+2 := ⟨k/3, by omega⟩
  rw [show (k+3)*(k+2) = 3*(3*a^2+9*a+6)+2 by rw [ha]; ring] at hc
  omega

/-- Prime-order fixed point bound for a first solution. -/
theorem minimal_fixed_bound {k : ℕ} (hk : 6 ≤ k) (hev : k % 2 = 0)
    (hmin : ∀ j, 2 < j → j < k → ¬ Property j)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    let e := (univ.filter (fun x => g x = x)).card
    e ≤ q ∧ (e % 2 = 0 → e ≤ 4) := by
  let e := (univ.filter (fun x => g x = x)).card
  change e ≤ q ∧ (e % 2 = 0 → e ≤ 4)
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  have hle : e ≤ k := (fixed_points_le_prime hα hκ hinj hsym hq hg hg1).1
  have hsum : e + g.support.card = 2*k := (card_fixed_add_support (g := g)).trans hα
  obtain ⟨m, hm⟩ := card_support_eq_mul hq hg
  rcases hq.eq_two_or_odd with rfl | ho
  · have hf := involution_fpf_even hk hev c hc g γ hsym hg hg1
    have hz : e = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ => hf x)
    omega
  have hodd : q % 2 = 1 := by omega
  have hq2 := hq.two_le
  by_cases he : e % 2 = 0
  · have hm2 : m % 2 = 0 := by
      have h : m*q % 2 = 0 := by omega
      rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod] at h
      exact h
    obtain ⟨j, hj⟩ : ∃ j, m = 2*j := ⟨m/2, by omega⟩
    rw [hj, mul_assoc] at hm
    have h4 : e ≤ 4 := by
      by_contra h
      obtain ⟨I, hI, hnf, hi⟩ := exists_invariant_cycles hq hg (i := j) (by omega)
      exact hmin (e/2) (by omega) (by omega)
        (fixed_points_property hα hκ hinj hsym hI hnf (s := e/2) (by omega) (by omega)
          (show e/2 + 1 ≤ e by omega))
    have h3 := not_two_mod_three hα hκ hinj (by omega) 0
    by_cases hq3 : q = 3
    · rw [hq3] at hm; omega
    omega
  · have hres := fixed_points_residue hα hκ (by omega) hinj hsym hq hg hg1
    have := Nat.mod_lt (k - 1) hq.pos
    change e ≤ _ ∨ e = _ ∧ _ at hres
    omega

end Erdos835

#print axioms Erdos835.fixed_points_property
#print axioms Erdos835.minimal_fixed_bound
