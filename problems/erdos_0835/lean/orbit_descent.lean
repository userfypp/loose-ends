module

public import problems.erdos_0835.lean.complement

/-!
# Erdős #835: descent to the orbits of a free prime action

Color an m-set of orbit indices by the color on the union of the *other* m orbits.
A nonzero residue for the number of extensions forces every fixed color to occur.
-/

@[expose] public section

namespace Erdos835
open Finset

/-- Label the orbits. Expansion preserves size up to a factor q, and every invariant
set containing an expansion expands a superset of the original labels. -/
lemma orbit_expansion {α : Type*} [Fintype α] [DecidableEq α] {q n : ℕ}
    (hα : Fintype.card α = q * n) {g : Equiv.Perm α} (hq : q.Prime)
    (hg : g ^ q = 1) (hf : ∀ z, g z ≠ z) :
    ∃ E : Finset (Fin n) → Finset α,
      (∀ U, (E U).card = q * U.card) ∧ (∀ U, (E U).map g.toEmbedding = E U) ∧
      ∀ U B, E U ⊆ B → B.map g.toEmbedding = B → ∃ V, U ⊆ V ∧ E V = B := by
  classical
  have hm : ∀ X : Finset α, X.filter (fun z => g z ≠ z) = X :=
    fun X => filter_eq_self.2 (fun z _ => hf z)
  have hall : (univ : Finset α).map g.toEmbedding = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_map]
  let Ω := orbsOf g q univ
  have hn : Ω.card = n := by
    have h := card_moved_eq hq hg hall
    rw [hm, card_univ, hα] at h
    exact Nat.eq_of_mul_eq_mul_left hq.pos h.symm
  let e := (Finset.equivFinOfCardEq hn).symm
  let O : Fin n → Finset α := fun j => (e j).val
  have ho : ∀ j, O j ∈ Ω := fun j => (e j).property
  have repr : ∀ j, ∃ x, O j = orbitSet g q x := by
    intro j
    obtain ⟨x, _, he⟩ := mem_image.1 (ho j)
    exact ⟨x, he.symm⟩
  let E := fun U : Finset (Fin n) => U.biUnion O
  refine ⟨E, ?_, ?_, ?_⟩
  · intro U
    unfold E
    rw [card_biUnion, sum_congr rfl (fun j _ => card_orbsOf_mem hq hg (ho j)),
      sum_const, smul_eq_mul, mul_comm]
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro z hzi hzj
    apply hij
    apply e.injective
    apply Subtype.ext
    change O i = O j
    obtain ⟨x, hx⟩ := repr i
    obtain ⟨y, hy⟩ := repr j
    rw [hx] at hzi ⊢
    rw [hy] at hzj ⊢
    rw [← orbitSet_eq_of_mem hq hg (hf x) hzi, ← orbitSet_eq_of_mem hq hg (hf y) hzj]
  · intro U
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
    obtain ⟨j, hj, hjy⟩ := mem_biUnion.1 hy
    refine mem_biUnion.2 ⟨j, hj, ?_⟩
    obtain ⟨x, hx⟩ := repr j
    rw [hx] at hjy ⊢
    rw [← orbitSet_invariant hq hg x]
    exact mem_map.2 ⟨y, hjy, rfl⟩
  · intro U B hUB hB
    refine ⟨univ.filter (fun j => O j ⊆ B), ?_, ?_⟩
    · intro j hj
      exact mem_filter.2 ⟨mem_univ _, fun z hz => hUB (mem_biUnion.2 ⟨j, hj, hz⟩)⟩
    apply Subset.antisymm
    · intro z hz
      obtain ⟨j, hj, hjz⟩ := mem_biUnion.1 hz
      exact (mem_filter.1 hj).2 hjz
    · intro z hz
      have hzΩ : orbitSet g q z ∈ Ω := mem_image.2
        ⟨z, mem_filter.2 ⟨mem_univ _, hf z⟩, rfl⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨_, hzΩ⟩
      have hjo : O j = orbitSet g q z := congrArg Subtype.val hj
      refine mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [hjo]; exact orbitSet_subset hB hz
      · rw [hjo]; exact mem_orbitSet_self hq z

/-- The nonzero residue forces a coloring on the set of orbits. -/
theorem orbit_descent {k q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m) (hk : k = q * m)
    (hr : ∀ L : ℕ, L * q = (k + q).choose (q - 1) → L % q ≠ 0)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ q = 1) (hf : ∀ z, g z ≠ z)
    (hfix : (univ.filter (fun i => γ i = i)).card = m + 1) : Property m := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  obtain ⟨E, hsize, hinv, hsup⟩ := orbit_expansion (n := 2 * m)
    (by rw [hα, hk]; ring) hq hg hf
  let e := Finset.equivFinOfCardEq hfix
  let d : Fin (k + 1) → Fin (m + 1) := fun i =>
    if h : γ i = i then e ⟨i, mem_filter.2 ⟨mem_univ _, h⟩⟩ else 0
  refine ⟨fun S => d (colExt c (E S.valᶜ)), ?_⟩
  intro A hA
  apply eq_univ_of_forall
  intro j
  obtain ⟨⟨i, hi⟩, hij⟩ := e.surjective j
  have hi' := (mem_filter.1 hi).2
  have hd : d i = j := by simpa [d, hi'] using hij
  have hqpos := hq.pos
  have ht : (E Aᶜ).card + q = k := by
    rw [hsize, ← Nat.mul_succ, hk, card_compl, Fintype.card_fin, hA,
      show (2 * m - (m + 1)).succ = m by omega]
  obtain ⟨L, hL, hmod⟩ := invariant_blocks_modEq hα hκ (extInj_of_property hc) hsym
    hg hi' (hinv Aᶜ) (by omega)
  rw [show k - (E Aᶜ).card = q by omega, show 2 * k - (E Aᶜ).card = k + q by omega,
    show k - 1 - (E Aᶜ).card = q - 1 by omega] at hL
  have hne := hr L hL
  unfold Nat.ModEq at hmod
  rw [← hmod] at hne
  obtain ⟨B, hB⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero
    (show (univ.filter (fun B : Finset (Fin (2 * k)) =>
      (B.card = k ∧ colExt c B = i ∧ E Aᶜ ⊆ B) ∧ B.map g.toEmbedding = B)).card ≠ 0 from
      fun hz => hne (by rw [hz, Nat.zero_mod])))
  obtain ⟨⟨hBc, hBi, hTB⟩, hBg⟩ := (mem_filter.1 hB).2
  obtain ⟨V, hV, he⟩ := hsup _ _ hTB hBg
  have hv : V.card = m := Nat.eq_of_mul_eq_mul_left hqpos
    (by rw [← hsize, he, hBc, hk])
  have hvc : Vᶜ.card = m := by rw [card_compl, Fintype.card_fin, hv]; omega
  refine mem_image.2 ⟨⟨Vᶜ, hvc⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
  · change Vᶜ ⊂ A
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => by rw [heq, hA] at hvc; omega⟩
    intro x hx
    by_contra hn
    exact (mem_compl.1 hx) (hV (mem_compl.2 hn))
  · change d (colExt c (E (Vᶜ)ᶜ)) = j
    rw [compl_compl, he, hBi, hd]

/-- At k = 18 seven fixed colors on twelve triples would imply P(6). -/
theorem seven_fixed_descent
    (c : {s : Finset (Fin 36) // s.card = 18} → Fin 19)
    (hc : ∀ A : Finset (Fin 36), A.card = 19 →
      (Finset.image c {s : {s : Finset (Fin 36) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin 19)))
    (g : Equiv.Perm (Fin 36)) (γ : Fin 19 → Fin 19)
    (hsym : IsSymm (colExt (k := 18) c) 18 g γ) (hg : g ^ 3 = 1) (hf : ∀ z, g z ≠ z)
    (hfix : (univ.filter (fun i => γ i = i)).card = 7) : Property 6 := by
  apply orbit_descent (k := 18) (q := 3) (by decide) (by decide) rfl _ c hc g γ hsym hg hf hfix
  intro L hL
  change L * 3 = 210 at hL
  omega

end Erdos835

#print axioms Erdos835.orbit_descent
#print axioms Erdos835.seven_fixed_descent
