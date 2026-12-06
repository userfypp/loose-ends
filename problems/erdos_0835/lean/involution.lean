module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import problems.erdos_0835.lean.symmetry

/-!
# Erdős #835: involutions with one fixed point (Section 10)

* `sts_involution_one_fixed` (Proposition 10.3): if a Steiner triple system on `v` points has an
  automorphism `σ` with `σ ∘ σ = id` and exactly one fixed point, then `v ≡ 1` or `3 (mod 8)`.
  This is Doyen's necessary condition for reverse Steiner triple systems. The proof counts the
  pairs that meet a set `N` of representatives of the transpositions in exactly one point,
  modulo 4.
* `involution_fixed_points` (Corollary 10.4): let `k` be even and let `(g, γ)` be a symmetry of a
  coloring with property `P(k)` with `g ^ 2 = 1` and `e` fixed points, `2 ≤ e ≤ k - 2`. Then
  `k ≡ 0` or `6 (mod 8)`. Deriving a fixed color class at an invariant `(k-3)`-set made of
  `e - 1` fixed points and transpositions gives a Steiner triple system on `k + 3` points with an
  involutory automorphism fixing exactly one point.
-/

@[expose] public section

namespace Erdos835

open Finset

section STS

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] in
/-- An invariant 3-set that contains a non-fixed point contains a fixed point. -/
lemma invariant_triple {σ : Equiv.Perm β} (hσ : ∀ x, σ (σ x) = x) {B : Finset β}
    (hB : B.map σ.toEmbedding = B) (hB3 : B.card = 3) {a : β} (ha : a ∈ B) (hna : σ a ≠ a) :
    ∃ c ∈ B, σ c = c := by
  have hmem : ∀ x ∈ B, σ x ∈ B := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem _ hx
  have hsa : σ a ∈ B := hmem a ha
  obtain ⟨c, hcB, hc⟩ : ∃ c ∈ B, c ∉ ({a, σ a} : Finset β) := by
    by_contra h
    have h' : B ⊆ {a, σ a} := fun x hx => by
      by_contra hx'
      exact h ⟨x, hx, hx'⟩
    have := Finset.card_le_card h'
    have := Finset.card_le_two (a := a) (b := σ a)
    omega
  refine ⟨c, hcB, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hsc := hmem c hcB
  by_contra hne
  -- B = {a, σ a, c}
  have hBeq : B = {a, σ a, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hB3, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hc.2)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hna, Ne.symm hc.1⟩
  rw [hBeq] at hsc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsc
  rcases hsc with h | h | h
  · exact hc.2 (by rw [← h, hσ])
  · exact hc.1 (σ.injective h)
  · exact hne h

/-- **Proposition 10.3.** A Steiner triple system with an involutory automorphism that fixes
exactly one point has `v ≡ 1` or `3 (mod 8)` points. -/
theorem sts_involution_one_fixed {S : Finset (Finset β)} (hS : IsSteiner S 2 3)
    (σ : Equiv.Perm β) (hσ : ∀ x, σ (σ x) = x) (hauto : ∀ B ∈ S, B.map σ.toEmbedding ∈ S)
    (o : β) (hfix : ∀ x, σ x = x ↔ x = o) :
    Fintype.card β % 8 = 1 ∨ Fintype.card β % 8 = 3 := by
  classical
  obtain ⟨hcard, huniq⟩ := hS
  set R := (Finset.univ : Finset β).erase o with hR
  set ef := Fintype.equivFin β
  set N := R.filter (fun x => (ef x : ℕ) < ef (σ x)) with hN
  have hne : ∀ x, x ≠ o → σ x ≠ x := fun x hx h => hx ((hfix x).1 h)
  have hso : σ o = o := (hfix o).2 rfl
  have hRm : ∀ x, x ∈ R ↔ x ≠ o := by simp [hR]
  have hNR : ∀ x ∈ N, x ∈ R := fun x hx => (Finset.mem_filter.1 hx).1
  have hoN : o ∉ N := fun h => (hRm o).1 (hNR o h) rfl
  have hσR : ∀ x, σ x ∈ R ↔ x ∈ R := by
    intro x
    rw [hRm, hRm]
    constructor
    · intro h hx; exact h (hx ▸ hso)
    · intro h hx; exact h (by rw [← hσ x, hx, hso])
  have hswap : ∀ x ∈ R, (σ x ∈ N ↔ x ∉ N) := by
    intro x hx
    have h1 : (ef x : ℕ) ≠ ef (σ x) := by
      intro h
      exact hne x ((hRm x).1 hx) (ef.injective (Fin.ext h)).symm
    simp only [hN, Finset.mem_filter, hσ, (hσR x).2 hx, hx, true_and]
    omega
  -- the two halves of R
  have hRN : (R \ N).card = N.card := by
    have : (R \ N) = N.map σ.toEmbedding := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hy, hyN⟩
        refine ⟨σ y, ?_, hσ y⟩
        exact (hswap y hy).2 hyN
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(hσR x).2 (hNR x hx), fun h => ((hswap x (hNR x hx)).1 h) hx⟩
    rw [this, Finset.card_map]
  have hRc : R.card = 2 * N.card := by
    rw [Finset.card_sdiff_of_subset (fun x hx => hNR x hx)] at hRN
    have := Finset.card_le_card (show N ⊆ R from fun x hx => hNR x hx)
    omega
  have hβ : Fintype.card β = 2 * N.card + 1 := by
    rw [← hRc, hR, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]
    have : 0 < Fintype.card β := Fintype.card_pos_iff.2 ⟨o⟩
    omega
  -- every pair lies in exactly one block
  have hpair : ∀ x y, x ≠ y → (S.filter (fun B => x ∈ B ∧ y ∈ B)).card = 1 := by
    intro x y hxy
    obtain ⟨B, ⟨hB, hsub⟩, hu⟩ := huniq {x, y} (Finset.card_pair hxy)
    rw [Finset.card_eq_one]
    refine ⟨B, ?_⟩
    ext B'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hB', hx, hy⟩
      refine hu B' ⟨hB', fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rintro rfl
      exact ⟨hB, hsub (by simp), hsub (by simp)⟩
  -- double counting of pairs {x, y} with x ∈ X, y ∈ Y, X and Y disjoint
  have hdouble : ∀ X Y : Finset β, Disjoint X Y →
      ∑ B ∈ S, (X.filter (· ∈ B)).card * (Y.filter (· ∈ B)).card = X.card * Y.card := by
    intro X Y hXY
    calc ∑ B ∈ S, (X.filter (· ∈ B)).card * (Y.filter (· ∈ B)).card
        = ∑ B ∈ S, ∑ x ∈ X, ∑ y ∈ Y, (if x ∈ B ∧ y ∈ B then 1 else 0) := by
          refine Finset.sum_congr rfl fun B _ => ?_
          simp only [Finset.card_filter, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp_all
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ B ∈ S, (if x ∈ B ∧ y ∈ B then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ x ∈ X, ∑ y ∈ Y, 1 := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          rw [← Finset.card_filter]
          exact hpair x y (fun h => Finset.disjoint_left.1 hXY hx (h ▸ hy))
      _ = X.card * Y.card := by simp
  set mix : Finset β → ℕ := fun B => (N.filter (· ∈ B)).card * ((R \ N).filter (· ∈ B)).card
    with hmix
  have hsum : ∑ B ∈ S, mix B = N.card * N.card := by
    rw [hdouble N (R \ N) Finset.disjoint_sdiff, hRN]
  have hsplit : ∀ B : Finset β, (N.filter (· ∈ B)).card + ((R \ N).filter (· ∈ B)).card =
      (B.erase o).card := by
    intro B
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
      ← Finset.filter_union, Finset.union_sdiff_of_subset (fun x hx => hNR x hx)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, hRm]
  -- blocks through o
  have hshape : ∀ B ∈ S, o ∈ B → ∀ a ∈ B, σ a ∈ B := by
    intro B hB hoB a haB
    by_cases hao : a = o
    · rw [hao, hso]; exact hoB
    obtain ⟨B', ⟨hB', hsub'⟩, hu'⟩ := huniq {a, σ a} (Finset.card_pair (Ne.symm (hne a hao)))
    have hinv : B'.map σ.toEmbedding = B' := by
      refine hu' _ ⟨hauto B' hB', fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact Finset.mem_map.2 ⟨σ a, hsub' (by simp), hσ a⟩
      · rw [h]; exact Finset.mem_map_of_mem _ (hsub' (by simp))
    obtain ⟨c, hcB', hc⟩ := invariant_triple hσ hinv (hcard B' hB') (hsub' (by simp))
      (hne a hao)
    have hco : c = o := (hfix c).1 hc
    obtain ⟨B0, _, hu0⟩ := huniq {o, a} (Finset.card_pair (Ne.symm hao))
    have e1 : B = B0 := hu0 B ⟨hB, fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption⟩
    have e2 : B' = B0 := hu0 B' ⟨hB', fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hco ▸ hcB'
      · exact hsub' (by simp)⟩
    rw [e1, ← e2]
    exact hsub' (by simp)
  have hmix_o : ∀ B ∈ S, o ∈ B → mix B = 1 := by
    intro B hB hoB
    have h2 : (B.erase o).card = 2 := by rw [Finset.card_erase_of_mem hoB, hcard B hB]
    obtain ⟨a, haB, hao⟩ : ∃ a ∈ B, a ≠ o := by
      by_contra h
      have : B ⊆ {o} := fun x hx => by
        by_contra hx'
        exact h ⟨x, hx, by simpa using hx'⟩
      have := Finset.card_le_card this
      rw [hcard B hB, Finset.card_singleton] at this
      omega
    have haR : a ∈ R := (hRm a).2 hao
    have hsa := hshape B hB hoB a haB
    have hsaR : σ a ∈ R := (hσR a).2 haR
    have hp := hsplit B
    rw [h2] at hp
    -- one of a, σ a is in N, the other in R \ N
    have hge : 1 ≤ (N.filter (· ∈ B)).card ∧ 1 ≤ ((R \ N).filter (· ∈ B)).card := by
      by_cases haN : a ∈ N
      · have hsaN : σ a ∉ N := fun h => ((hswap a haR).1 h) haN
        exact ⟨Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨haN, haB⟩⟩,
          Finset.card_pos.2 ⟨σ a, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hsaR, hsaN⟩, hsa⟩⟩⟩
      · have hsaN : σ a ∈ N := (hswap a haR).2 haN
        exact ⟨Finset.card_pos.2 ⟨σ a, Finset.mem_filter.2 ⟨hsaN, hsa⟩⟩,
          Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨haR, haN⟩, haB⟩⟩⟩
    simp only [hmix]
    obtain ⟨h1, h1'⟩ := hge
    have : (N.filter (· ∈ B)).card = 1 := by omega
    rw [this]
    omega
  -- blocks avoiding o
  have hmix_even : ∀ B ∈ S, o ∉ B → Even (mix B) := by
    intro B hB hoB
    have hp := hsplit B
    rw [Finset.erase_eq_of_notMem hoB, hcard B hB] at hp
    simp only [hmix]
    generalize (N.filter (· ∈ B)).card = p at hp ⊢
    generalize ((R \ N).filter (· ∈ B)).card = q at hp ⊢
    obtain rfl : q = 3 - p := by omega
    have : p ≤ 3 := by omega
    interval_cases p <;> decide
  have hmix_map : ∀ B, o ∉ B → mix (B.map σ.toEmbedding) = mix B := by
    intro B hoB
    have hBR : ∀ x ∈ B, x ∈ R := fun x hx => (hRm x).2 (fun h => hoB (h ▸ hx))
    have e1 : N.filter (· ∈ B.map σ.toEmbedding) = ((R \ N).filter (· ∈ B)).map σ.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_sdiff, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hyN, x, hxB, rfl⟩
        exact ⟨x, ⟨⟨hBR x hxB, fun h => ((hswap x (hBR x hxB)).1 hyN) h⟩, hxB⟩, rfl⟩
      · rintro ⟨x, ⟨⟨hxR, hxN⟩, hxB⟩, rfl⟩
        exact ⟨(hswap x hxR).2 hxN, x, hxB, rfl⟩
    have e2 : (R \ N).filter (· ∈ B.map σ.toEmbedding) = (N.filter (· ∈ B)).map σ.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_sdiff, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨hyR, hyN⟩, x, hxB, rfl⟩
        refine ⟨x, ⟨?_, hxB⟩, rfl⟩
        by_contra hxN
        exact hyN ((hswap x (hBR x hxB)).2 hxN)
      · rintro ⟨x, ⟨hxN, hxB⟩, rfl⟩
        exact ⟨⟨(hσR x).2 (hNR x hxN), fun h => ((hswap x (hNR x hxN)).1 h) hxN⟩, x, hxB, rfl⟩
    simp only [hmix]
    rw [e1, e2, Finset.card_map, Finset.card_map, Nat.mul_comm]
  -- the sum over blocks avoiding o vanishes modulo 4
  have hT : ((∑ B ∈ S.filter (fun B => o ∉ B), mix B : ℕ) : ZMod 4) = 0 := by
    push_cast
    refine Finset.sum_involution (fun B _ => B.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨hBS, hoB⟩ := Finset.mem_filter.1 hB
      rw [hmix_map B hoB]
      obtain ⟨m, hm⟩ := hmix_even B hBS hoB
      rw [hm]
      push_cast
      rw [show ((m : ZMod 4) + m + (m + m)) = (4 : ℕ) * (m : ZMod 4) by push_cast; ring]
      rw [show ((4 : ℕ) : ZMod 4) = 0 from rfl, zero_mul]
    · intro B hB _ heq
      obtain ⟨hBS, hoB⟩ := Finset.mem_filter.1 hB
      obtain ⟨a, haB⟩ : B.Nonempty := by
        rw [← Finset.card_pos, hcard B hBS]; omega
      have hao : a ≠ o := fun h => hoB (h ▸ haB)
      obtain ⟨c, hcB, hc⟩ := invariant_triple hσ heq (hcard B hBS) haB (hne a hao)
      exact hoB ((hfix c).1 hc ▸ hcB)
    · intro B hB
      obtain ⟨hBS, hoB⟩ := Finset.mem_filter.1 hB
      refine Finset.mem_filter.2 ⟨hauto B hBS, fun h => hoB ?_⟩
      obtain ⟨x, hx, hxo⟩ := Finset.mem_map.1 h
      have : x = o := by
        simp only [Equiv.toEmbedding_apply] at hxo
        rw [← hσ x, hxo, hso]
      exact this ▸ hx
    · intro B _
      rw [Finset.map_map]
      convert Finset.map_refl (s := B)
      ext x
      simp [hσ]
  -- blocks through o: their number is N.card
  have hSo : (S.filter (fun B => o ∈ B)).card = N.card := by
    have h := hdouble {o} R (Finset.disjoint_singleton_left.2 (by simp [hR]))
    rw [Finset.card_singleton, one_mul, hRc] at h
    rw [← Finset.sum_filter_add_sum_filter_not S (fun B => o ∈ B)] at h
    have h0 : ∑ B ∈ S.filter (fun B => ¬ o ∈ B),
        (({o} : Finset β).filter (· ∈ B)).card * (R.filter (· ∈ B)).card = 0 := by
      refine Finset.sum_eq_zero fun B hB => ?_
      have : ({o} : Finset β).filter (· ∈ B) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.notMem_empty, iff_false, not_and]
        rintro rfl; exact (Finset.mem_filter.1 hB).2
      rw [this]; simp
    have h2 : ∑ B ∈ S.filter (fun B => o ∈ B),
        (({o} : Finset β).filter (· ∈ B)).card * (R.filter (· ∈ B)).card =
        ∑ B ∈ S.filter (fun B => o ∈ B), 2 := by
      refine Finset.sum_congr rfl fun B hB => ?_
      obtain ⟨hBS, hoB⟩ := Finset.mem_filter.1 hB
      have e1 : ({o} : Finset β).filter (· ∈ B) = {o} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hoB⟩
      have e2 : R.filter (· ∈ B) = B.erase o := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, hRm]
      rw [e1, e2, Finset.card_singleton, Finset.card_erase_of_mem hoB, hcard B hBS]
    rw [h0, h2, Finset.sum_const, smul_eq_mul, add_zero] at h
    omega
  -- assemble
  have hmain : N.card * N.card = N.card + ∑ B ∈ S.filter (fun B => o ∉ B), mix B := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not S (fun B => o ∈ B),
      Finset.sum_congr rfl (fun B hB => hmix_o B (Finset.mem_filter.1 hB).1
        (Finset.mem_filter.1 hB).2), Finset.sum_const, smul_eq_mul, mul_one, hSo]
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ 4).1 hT
  rw [hm] at hmain
  have hmod : (N.card % 4) * (N.card % 4) % 4 = N.card % 4 := by
    rw [← Nat.mul_mod, hmain]
    omega
  have hr : N.card % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize hr' : N.card % 4 = r at hmod hr
  interval_cases r <;> simp at hmod <;> omega

end STS

section Coloring

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {col : Finset α → κ} {k : ℕ}

/-- The extensions of a `(k-1)`-set take every color. -/
lemma ext_surj (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) {W : Finset α} (hWc : W.card + 1 = k) (i : κ) :
    ∃ y ∉ W, col (insert y W) = i := by
  have einj : Set.InjOn (fun x => col (insert x W)) (Wᶜ : Finset α) := fun x hx y hy hxy =>
    hinj W hWc x y (Finset.mem_compl.1 hx) (Finset.mem_compl.1 hy) hxy
  have hsurj : Wᶜ.image (fun x => col (insert x W)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn einj, Finset.card_compl, hα, hκ]
    omega
  obtain ⟨y, hy, hyi⟩ := Finset.mem_image.1 (hsurj ▸ Finset.mem_univ i)
  exact ⟨y, Finset.mem_compl.1 hy, hyi⟩

/-- Derived design of a color class at a set `D` of size `k - r`, on the complement of `D`. -/
theorem derived_steiner (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) {D : Finset α} {r : ℕ} (hr : 1 ≤ r) (hD : D.card + r = k) (i : κ) :
    IsSteiner ((Finset.univ : Finset (Finset {x // x ∉ D})).filter
      (fun B => B.card = r ∧ col (D ∪ B.map (Function.Embedding.subtype _)) = i)) (r - 1) r := by
  refine ⟨fun B hB => (Finset.mem_filter.1 hB).2.1, fun T hT => ?_⟩
  set emb : {x // x ∉ D} ↪ α := Function.Embedding.subtype _
  set W := D ∪ T.map emb with hW
  have hdisj : ∀ (B : Finset {x // x ∉ D}), Disjoint D (B.map emb) := by
    intro B
    rw [Finset.disjoint_left]
    intro x hx hxB
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hxB
    exact y.2 hx
  have hWc : W.card + 1 = k := by
    rw [hW, Finset.card_union_of_disjoint (hdisj T), Finset.card_map, hT]; omega
  have hins : ∀ z : {x // x ∉ D}, D ∪ (insert z T).map emb = insert z.1 W := by
    intro z
    rw [Finset.map_insert, hW]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hnotW : ∀ z : {x // x ∉ D}, z ∉ T → z.1 ∉ W := by
    intro z hz h
    rcases Finset.mem_union.1 h with h | h
    · exact z.2 h
    · obtain ⟨w, hw, hwz⟩ := Finset.mem_map.1 h
      exact hz (Subtype.ext hwz ▸ hw)
  obtain ⟨y, hyW, hyi⟩ := ext_surj hα hκ hinj hWc i
  have hyD : y ∉ D := fun h => hyW (Finset.mem_union_left _ h)
  have hyT : (⟨y, hyD⟩ : {x // x ∉ D}) ∉ T := fun h =>
    hyW (Finset.mem_union_right _ (Finset.mem_map_of_mem emb h))
  refine ⟨insert ⟨y, hyD⟩ T, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
    Finset.subset_insert _ _⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hyT, hT]; omega
  · rw [hins]; exact hyi
  · rintro B ⟨hB, hTB⟩
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    obtain ⟨z, hzT, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hTB, by omega⟩
    rw [hins] at hBi
    have := hinj W hWc z.1 y (hnotW z hzT) hyW (hBi.trans hyi.symm)
    have : z = ⟨y, hyD⟩ := Subtype.ext this
    rw [this]

end Coloring

/-- **Corollary 10.4.** Let `k` be even and let `(g, γ)` be a symmetry of a coloring with
property `P(k)`, with `g ^ 2 = 1` and `e` fixed points, `2 ≤ e ≤ k - 2`. Then
`k ≡ 0` or `6 (mod 8)`. -/
theorem involution_fixed_points {k : ℕ} (hk : Even k)
    (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k + 1))))
    (g : Equiv.Perm (Fin (2 * k))) (γ : Fin (k + 1) → Fin (k + 1))
    (hsym : IsSymm (colExt c) k g γ) (hg : g ^ 2 = 1)
    (h2 : 2 ≤ (Finset.univ.filter (fun x => g x = x)).card)
    (hek : (Finset.univ.filter (fun x => g x = x)).card + 2 ≤ k) :
    k % 8 = 0 ∨ k % 8 = 6 := by
  classical
  set F := Finset.univ.filter (fun x => g x = x) with hF
  have hinj := extInj_of_property hc
  have hα : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hκ : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  have hgg : ∀ x, g (g x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, ← pow_two, hg, Equiv.Perm.one_apply]
  have hsupp : g.support.card + F.card = 2 * k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (fun x => g x = x)
    rw [Finset.card_univ, hα] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hs, add_comm]
    convert this using 2
  obtain ⟨n, hn⟩ := card_support_eq_mul Nat.prime_two hg
  obtain ⟨k2, hk2⟩ := hk
  have hfix_of_F : ∀ {T : Finset (Fin (2 * k))}, T ⊆ F → ∀ x ∈ T, g x = x :=
    fun hT x hx => (Finset.mem_filter.1 (hT hx)).2
  -- a fixed color: an invariant (k+1)-set with one fixed point
  obtain ⟨I1, hI1, hI1nf, hI1c⟩ := exists_invariant_cycles (g := g) Nat.prime_two hg
    (i := k2) (by omega)
  obtain ⟨F1, hF1F, hF1c⟩ := Finset.exists_subset_card_eq (s := F) (n := 1) (by omega)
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
  -- the invariant (k-3)-set D: e - 1 fixed points and transpositions
  obtain ⟨I2, hI2, hI2nf, hI2c⟩ := exists_invariant_cycles (g := g) Nat.prime_two hg
    (i := (k - 2 - F.card) / 2) (by omega)
  obtain ⟨F0, hF0F, hF0c⟩ := Finset.exists_subset_card_eq (s := F) (n := F.card - 1) (by omega)
  have hI2F : Disjoint I2 F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    exact hI2nf x hx (Finset.mem_filter.1 hxF).2
  set D := I2 ∪ F0 with hD
  have hDinv : D.map g.toEmbedding = D := map_union_fixed hI2 (hfix_of_F hF0F)
  have hDc : D.card + 3 = k := by
    rw [hD, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hF0F hI2F), hI2c,
      hF0c]
    omega
  have hgD : ∀ x, g x ∈ D ↔ x ∈ D := by
    intro x
    constructor
    · intro h
      rw [← hDinv] at h
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 h
      exact (g.injective hyx) ▸ hy
    · intro h
      rw [← hDinv]
      exact Finset.mem_map_of_mem _ h
  set σ : Equiv.Perm {x // x ∉ D} := g.subtypePerm (fun x => by simp [hgD]) with hσ
  have hσσ : ∀ x, σ (σ x) = x := fun x => Subtype.ext (hgg x.1)
  have hSt := derived_steiner hα hκ hinj (by omega : 1 ≤ 3) hDc i0
  simp only [show (3 - 1 : ℕ) = 2 from rfl] at hSt
  have hdisj : ∀ (B : Finset {x // x ∉ D}), Disjoint D (B.map (Function.Embedding.subtype _)) := by
    intro B
    rw [Finset.disjoint_left]
    intro x hx hxB
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hxB
    exact y.2 hx
  have hauto : ∀ B ∈ (Finset.univ : Finset (Finset {x // x ∉ D})).filter
      (fun B => B.card = 3 ∧ colExt c (D ∪ B.map (Function.Embedding.subtype _)) = i0),
      B.map σ.toEmbedding ∈ (Finset.univ : Finset (Finset {x // x ∉ D})).filter
      (fun B => B.card = 3 ∧ colExt c (D ∪ B.map (Function.Embedding.subtype _)) = i0) := by
    intro B hB
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.card_map, hBc], ?_⟩
    have hcardk : (D ∪ B.map (Function.Embedding.subtype _)).card = k := by
      rw [Finset.card_union_of_disjoint (hdisj B), Finset.card_map, hBc]; omega
    have : D ∪ (B.map σ.toEmbedding).map (Function.Embedding.subtype _) =
        (D ∪ B.map (Function.Embedding.subtype _)).map g.toEmbedding := by
      rw [Finset.map_union, hDinv, Finset.map_map, Finset.map_map]
      congr 1
    rw [this, hsym _ hcardk, hBi, hi0']
  -- the unique fixed point of σ
  obtain ⟨o, ho⟩ : ∃ o, F \ F0 = {o} := by
    rw [← Finset.card_eq_one, Finset.card_sdiff_of_subset hF0F, hF0c]
    omega
  have hoF : o ∈ F \ F0 := ho ▸ Finset.mem_singleton_self o
  have hoD : o ∉ D := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hI2nf o h (Finset.mem_filter.1 (Finset.mem_sdiff.1 hoF).1).2
    · exact (Finset.mem_sdiff.1 hoF).2 h
  have hfixσ : ∀ x, σ x = x ↔ x = ⟨o, hoD⟩ := by
    intro x
    constructor
    · intro h
      have hgx : g x.1 = x.1 := congrArg Subtype.val h
      have hxF : x.1 ∈ F \ F0 := Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hgx⟩,
        fun h' => x.2 (Finset.mem_union_right _ h')⟩
      rw [ho, Finset.mem_singleton] at hxF
      exact Subtype.ext hxF
    · rintro rfl
      exact Subtype.ext (Finset.mem_filter.1 (Finset.mem_sdiff.1 hoF).1).2
  have hmod := sts_involution_one_fixed hSt σ hσσ hauto ⟨o, hoD⟩ hfixσ
  have hcardD : Fintype.card {x // x ∉ D} = k + 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    omega
  rw [hcardD] at hmod
  omega

end Erdos835
