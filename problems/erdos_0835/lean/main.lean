module

public import problems.erdos_0835.lean.coloring
public import problems.erdos_0835.lean.symmetry
public import problems.erdos_0835.lean.involution
public import problems.erdos_0835.lean.prime_order
public import problems.erdos_0835.lean.color_fixing
public import problems.erdos_0835.lean.pair_count
public import problems.erdos_0835.lean.fixed_bound
public import problems.erdos_0835.lean.types
public import problems.erdos_0835.lean.complement
public import problems.erdos_0835.lean.transversal
public import problems.erdos_0835.lean.orbit_descent
public import problems.erdos_0835.lean.minimal

/-!
# Erdős #835: partial result

If `Property k` holds, a Steiner system `S(t, t+1, k+1+t)` exists for every
`t + 1 ≤ k`. In particular, if `S(4, 5, 15)` (resp. `S(4, 5, 17)`) does not exist,
`Property 10` (resp. `Property 12`) is false. Those nonexistence results are
classical computational results and are kept as explicit hypotheses, never as axioms.
-/

@[expose] public section

namespace Erdos835

/-- From `S(k-1, k, 2k)`, derive `k-1-t` times down to `S(t, t+1, k+1+t)`. -/
theorem steiner_of_property {k : ℕ} (h : Property k) (t : ℕ) (ht : t + 1 ≤ k) :
    SteinerExists t (t + 1) (k + 1 + t) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h1 := steiner_of_property_aux (by omega) h
  refine steinerExists_iterate j ?_
  have e1 : t + 1 + j - 1 = t + j := by omega
  have e2 : 2 * (t + 1 + j) = t + 1 + j + 1 + t + j := by omega
  rw [e1, e2] at h1
  exact h1

theorem not_property_10 (h : ¬ SteinerExists 4 5 15) : ¬ Property 10 :=
  fun hp => h (steiner_of_property hp 4 (by omega))

theorem not_property_12 (h : ¬ SteinerExists 4 5 17) : ¬ Property 12 :=
  fun hp => h (steiner_of_property hp 4 (by omega))

end Erdos835
