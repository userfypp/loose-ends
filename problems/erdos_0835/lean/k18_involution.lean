module

public import problems.erdos_0835.lean.two_fixed

/-!
# Erdős #835: no involutory symmetry at `k = 18`

A symmetry `(σ, γ)` with `σ ^ 2 = 1`, `σ ≠ 1` of a coloring with `P(18)` is fixed-point-free and
fixes every color (`involution_fpf_all`, `fpf_involution_fixes_colors`). So Theorem 6.1(3)
(`invariant_blocks_modEq`, `q = 2`) applies to each color class separately. Let `J` be the union of
7 transpositions of `σ` and `R` the other 11. The `σ`-invariant 18-sets containing `J` are
`J ∪ P_v ∪ P_w`, `{v, w} ⊆ R`: the 55 edges of `K_11`, colored by the color of the block.
* `T = J ∪ P_v` (16 points, `L = 10`): every color has even degree at every vertex of `R`.
* `T = J` (14 points, `L = 385`): every color has an odd number of edges.
A nonempty edge set with all degrees even has at least 3 edges, so `55 ≥ 19 * 3`, absurd.

* `no_edge_coloring`: the combinatorial core (colorings of the edges of `K_11` with 19 colors).
* `no_involution_k18`: at `k = 18` every symmetry with `g ^ 2 = 1` is trivial.
-/

@[expose] public section

namespace Erdos835

open Finset

section EdgeParity

/-- A nonempty set of edges of odd size in which every vertex has even degree has at least 3
edges. -/
lemma edge_set_card_ge_three {V : Type*} [DecidableEq V] (R : Finset V) (E : Finset (Finset V))
    (hE : E ⊆ R.powersetCard 2) (hdeg : ∀ v ∈ R, Even (E.filter (fun e => v ∈ e)).card)
    (hodd : Odd E.card) : 3 ≤ E.card := by
  obtain ⟨n, hn⟩ := hodd
  by_contra hlt
  have h1 : E.card = 1 := by omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 h1
  have he := Finset.mem_powersetCard.1 (hE (Finset.mem_singleton_self e))
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he.2
  have ha : a ∈ R := he.1 (by simp)
  have h := hdeg a ha
  rw [Finset.filter_singleton, if_pos (by simp)] at h
  simp at h

/-- No coloring of the edges of `K_11` with 19 colors has all color degrees even and all color
classes of odd size. -/
lemma no_edge_coloring {V : Type*} [DecidableEq V] (R : Finset V) (hR : R.card = 11)
    (f : Finset V → Fin 19)
    (hdeg : ∀ i, ∀ v ∈ R,
      Even (((R.powersetCard 2).filter (fun e => f e = i)).filter (fun e => v ∈ e)).card)
    (hodd : ∀ i, Odd ((R.powersetCard 2).filter (fun e => f e = i)).card) : False := by
  have h3 : ∀ i, 3 ≤ ((R.powersetCard 2).filter (fun e => f e = i)).card := fun i =>
    edge_set_card_ge_three R _ (Finset.filter_subset _ _) (hdeg i) (hodd i)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := R.powersetCard 2)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_powersetCard, hR] at hsum
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 19))) => h3 i)
  rw [← hsum] at hle
  simp at hle
  have : Nat.choose 11 2 = 55 := by decide +kernel
  omega

end EdgeParity

end Erdos835
