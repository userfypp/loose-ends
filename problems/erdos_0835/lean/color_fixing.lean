module

public import problems.erdos_0835.lean.prime_order

/-!
# Erdős #835: point permutations that fix every color (Section 2)

* `color_fixing_prime` (Proposition 2 of the notes): let `g` be a permutation of the points with
  `g ^ q = 1`, `q` prime, `g ≠ 1`, that preserves every color class of a coloring with property
  `P(k)`. Then `g` has no fixed point, `q ∣ k` and `q ∣ k / q + 1`.
* `color_fixing_k16`: for `k = 16`, every permutation of the points that preserves every color
  class is the identity.

The first part uses a `k`-set made of whole cycles, fixed points and a proper segment of one
more cycle: it shares `k - 1` points with its image, so the two get different colors. The second
part counts, modulo `q`, the blocks of each color that contain a union of `k / q - 1` cycles.
-/

@[expose] public section

namespace Erdos835

open Finset

section General

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {col : Finset α → κ} {k : ℕ} {g : Equiv.Perm α}

omit [Fintype α] [DecidableEq α] in
/-- A point moved by `g`, with `g ^ q = 1` and `q` prime, is moved by `g ^ r` for `0 < r < q`. -/
lemma pow_apply_ne {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) {x : α} (hx : g x ≠ x) {r : ℕ}
    (hr0 : 0 < r) (hrq : r < q) : (g ^ r) x ≠ x := by
  intro h
  have h1 : Function.IsPeriodicPt g r x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.iterate_eq_pow] at *
    exact h
  have h2 : Function.IsPeriodicPt g q x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, hg]
    rfl
  have h3 := h1.gcd h2
  have hcop : Nat.gcd r q = 1 :=
    ((Nat.Prime.coprime_iff_not_dvd hq).2 (fun hd => absurd (Nat.le_of_dvd hr0 hd) (by omega))).symm
  rw [hcop] at h3
  exact hx h3

omit [Fintype α] in
lemma pow_apply_notMem {J : Finset α} (hJ : J.map g.toEmbedding = J) {x : α} (hxJ : x ∉ J)
    (n : ℕ) : (g ^ n) x ∉ J := by
  induction n with
  | zero => simpa using hxJ
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact not_mem_of_invariant hJ ih

omit [Fintype α] [DecidableEq α] in
lemma pow_apply_injOn {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) {x : α} (hx : g x ≠ x) :
    Set.InjOn (fun j => (g ^ j) x) (Finset.range q : Set ℕ) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · apply pow_apply_ne hq hg hx (r := j - i) (by omega) (by omega)
    have : (g ^ i) ((g ^ (j - i)) x) = (g ^ i) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
      exact hij.symm
    exact (g ^ i).injective this
  · apply pow_apply_ne hq hg hx (r := i - j) (by omega) (by omega)
    have : (g ^ j) ((g ^ (i - j)) x) = (g ^ j) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
      exact hij
    exact (g ^ j).injective this

omit [Fintype α] [Fintype κ] [DecidableEq κ] in
/-- **Segment argument.** If `g` preserves every color class, a `g`-invariant set `J` avoiding a
moved point `x`, together with the segment `x, g x, …, g^(r-1) x` (`0 < r < q`), cannot have `k`
points. -/
theorem segment_contra (hinj : ExtInj col k)
    (hfix : ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = col A)
    {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) {x : α} (hx : g x ≠ x)
    {J : Finset α} (hJ : J.map g.toEmbedding = J) (hxJ : x ∉ J)
    {r : ℕ} (hr0 : 0 < r) (hrq : r < q) (hk : J.card + r = k) : False := by
  have hinjx := pow_apply_injOn hq hg hx
  set V := (Finset.range (r - 1)).image (fun j => (g ^ (j + 1)) x) with hV
  set U := J ∪ V with hU
  have hVJ : Disjoint J V := by
    rw [Finset.disjoint_left]
    intro y hyJ hyV
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hyV
    exact pow_apply_notMem hJ hxJ _ hyJ
  have hVc : V.card = r - 1 := by
    rw [hV, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := hinjx (by simp; omega) (by simp; omega) hij
    omega
  have hUc : U.card + 1 = k := by
    rw [hU, Finset.card_union_of_disjoint hVJ, hVc]; omega
  have hxU : x ∉ U := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hxJ h
    · obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_range] at hj
      exact pow_apply_ne hq hg hx (r := j + 1) (by omega) (by omega) hjx
  have hrU : (g ^ r) x ∉ U := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact pow_apply_notMem hJ hxJ r h
    · obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_range] at hj
      have := hinjx (by simp; omega) (by simp; omega) hjx
      omega
  have hgpow : ∀ n, g ((g ^ n) x) = (g ^ (n + 1)) x := fun n => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hmap : (insert x U).map g.toEmbedding = insert ((g ^ r) x) U := by
    rw [Finset.map_insert, hU, Finset.map_union, hJ]
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, hV, Finset.mem_image,
      Finset.mem_range, Equiv.toEmbedding_apply]
    constructor
    · rintro (h | h | ⟨z, ⟨j, hj, rfl⟩, rfl⟩)
      · rw [h]
        by_cases hr1 : r = 1
        · left; rw [hr1, pow_one]
        · right; right; exact ⟨0, by omega, by rw [zero_add, pow_one]⟩
      · right; left; exact h
      · rw [hgpow]
        by_cases hjr : j + 2 = r
        · left; rw [← hjr]
        · right; right; exact ⟨j + 1, by omega, rfl⟩
    · rintro (h | h | ⟨j, hj, rfl⟩)
      · rw [h]
        by_cases hr1 : r = 1
        · left; rw [hr1, pow_one]
        · right; right
          refine ⟨(g ^ (r - 2 + 1)) x, ⟨r - 2, by omega, rfl⟩, ?_⟩
          rw [hgpow]; congr 2; omega
      · right; left; exact h
      · by_cases hj0 : j = 0
        · left; rw [hj0, zero_add, pow_one]
        · right; right
          refine ⟨(g ^ (j - 1 + 1)) x, ⟨j - 1, by omega, rfl⟩, ?_⟩
          rw [hgpow]; congr 2; omega
  have hAc : (insert x U).card = k := by rw [Finset.card_insert_of_notMem hxU]; omega
  have hcol := hfix _ hAc
  rw [hmap] at hcol
  have := hinj U hUc _ _ hrU hxU hcol
  exact pow_apply_ne hq hg hx hr0 hrq this

omit [Fintype α] [DecidableEq α] in
lemma pow_mod_apply {q : ℕ} (hg : g ^ q = 1) (x : α) (n : ℕ) : (g ^ n) x = (g ^ (n % q)) x := by
  conv_lhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hg, one_pow, one_mul]

/-- The orbit of `x` under `g`, when `g ^ q = 1`. -/
def orbitSet (g : Equiv.Perm α) (q : ℕ) (x : α) : Finset α :=
  (Finset.range q).image (fun j => (g ^ j) x)

omit [Fintype α] in
lemma pow_mem_orbitSet {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (x : α) (n : ℕ) :
    (g ^ n) x ∈ orbitSet g q x := by
  rw [pow_mod_apply hg]
  exact Finset.mem_image.2 ⟨n % q, Finset.mem_range.2 (Nat.mod_lt _ hq.pos), rfl⟩

omit [Fintype α] in
lemma card_orbitSet {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) {x : α} (hx : g x ≠ x) :
    (orbitSet g q x).card = q := by
  rw [orbitSet, Finset.card_image_of_injOn (pow_apply_injOn hq hg hx), Finset.card_range]

omit [Fintype α] in
lemma orbitSet_invariant {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (x : α) :
    (orbitSet g q x).map g.toEmbedding = orbitSet g q x := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
    simp only [Equiv.toEmbedding_apply]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    exact pow_mem_orbitSet hq hg x _
  · rw [Finset.card_map]

omit [Fintype α] [DecidableEq α] in
lemma pow_apply_mem {J : Finset α} (hJ : J.map g.toEmbedding = J) {x : α} (hxJ : x ∈ J)
    (n : ℕ) : (g ^ n) x ∈ J := by
  induction n with
  | zero => simpa using hxJ
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← hJ]
    exact Finset.mem_map_of_mem _ ih

omit [Fintype α] in
lemma orbitSet_subset {q : ℕ} {J : Finset α} (hJ : J.map g.toEmbedding = J) {x : α}
    (hxJ : x ∈ J) : orbitSet g q x ⊆ J := by
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
  exact pow_apply_mem hJ hxJ j

omit [Fintype α] in
lemma orbitSet_disjoint {q : ℕ} {J : Finset α}
    (hJ : J.map g.toEmbedding = J) {x : α} (hxJ : x ∉ J) : Disjoint J (orbitSet g q x) := by
  rw [Finset.disjoint_left]
  intro y hyJ hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
  exact pow_apply_notMem hJ hxJ j hyJ

omit [Fintype κ] [DecidableEq κ] in
/-- A `k`-set of whole cycles, `s` fixed points and a proper segment of length `r` of one more
cycle gives a contradiction. -/
theorem split_contra (hinj : ExtInj col k)
    (hfix : ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = col A)
    {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) {a s r : ℕ} (hr0 : 0 < r) (hrq : r < q)
    (ha : (a + 1) * q ≤ g.support.card)
    (hs : s ≤ (Finset.univ.filter (fun x => g x = x)).card) (hk : a * q + s + r = k) : False := by
  have ha' : a * q + q ≤ g.support.card := by rw [add_mul, one_mul] at ha; exact ha
  have hq0 := hq.pos
  obtain ⟨I, hI, hImov, hIc⟩ := exists_invariant_cycles hq hg (i := a) (by omega)
  have hIsupp : I ⊆ g.support := fun x hx => Equiv.Perm.mem_support.2 (hImov x hx)
  obtain ⟨x, hxs, hxI⟩ : ∃ x ∈ g.support, x ∉ I :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [hIc]; omega)
  have hx : g x ≠ x := Equiv.Perm.mem_support.1 hxs
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hs
  have hSfix : ∀ y ∈ S, g y = y := fun y hy => (Finset.mem_filter.1 (hS hy)).2
  have hJ := map_union_fixed hI hSfix
  have hdisj : Disjoint I S := by
    rw [Finset.disjoint_left]
    intro y hyI hyS
    exact hImov y hyI (hSfix y hyS)
  have hxJ : x ∉ I ∪ S := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hxI h
    · exact hx (hSfix x h)
  refine segment_contra hinj hfix hq hg hx hJ hxJ hr0 hrq ?_
  rw [Finset.card_union_of_disjoint hdisj, hIc, hSc]
  omega

/-- Arithmetic part of the first two claims: unless `f = 0` and `q ∣ k`, a `k`-set of `a` whole
cycles (not all of them), `s ≤ f` fixed points and a proper segment of length `r` exists. -/
lemma exists_split {q m f k : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hmf : m * q + f = 2 * k) (h : ¬ (f = 0 ∧ q ∣ k)) :
    ∃ a s r, 0 < r ∧ r < q ∧ (a + 1) * q ≤ m * q ∧ s ≤ f ∧ a * q + s + r = k := by
  have hM : 1 * 2 ≤ m * q := Nat.mul_le_mul hm hq
  suffices ht : ∃ t, 1 ≤ t ∧ t < m * q ∧ t ≤ k ∧ k ≤ t + f ∧ ¬ q ∣ t by
    obtain ⟨t, ht1, htm, htk, htf, htq⟩ := ht
    have hr : t % q ≠ 0 := fun h0 => htq (Nat.dvd_of_mod_eq_zero h0)
    have hdm := Nat.div_add_mod' t q
    have ham : t / q < m := Nat.lt_of_mul_lt_mul_right (a := q) (by omega)
    refine ⟨t / q, k - t, t % q, by omega, Nat.mod_lt _ (by omega),
      Nat.mul_le_mul_right q ham, by omega, by omega⟩
  by_cases hf : f = 0
  · have hqk : ¬ q ∣ k := fun hd => h ⟨hf, hd⟩
    exact ⟨k, by omega, by omega, le_rfl, by omega, hqk⟩
  · set T := min k (m * q - 1) with hT
    by_cases hqT : q ∣ T
    · have hT1 : 1 ≤ T := by omega
      have hqT' : q ≤ T := Nat.le_of_dvd hT1 hqT
      refine ⟨T - 1, by omega, by omega, by omega, by omega, fun hd => ?_⟩
      have h1 : q ∣ T - (T - 1) := Nat.dvd_sub hqT hd
      rw [show T - (T - 1) = 1 by omega] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    · exact ⟨T, by omega, by omega, by omega, by omega, hqT⟩

/-- **Proposition 2.** A permutation `g ≠ 1` of prime order `q` that preserves every color class
has no fixed point, `q ∣ k` and `q ∣ k / q + 1`. -/
theorem color_fixing_prime (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hk : 2 ≤ k) (hinj : ExtInj col k)
    (hfix : ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = col A)
    {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    (∀ x, g x ≠ x) ∧ q ∣ k ∧ q ∣ k / q + 1 := by
  have := Fact.mk hq
  have hq2 := hq.two_le
  obtain ⟨m, hm⟩ := card_support_eq_mul hq hg
  set f := (Finset.univ.filter (fun x => g x = x)).card with hf
  have hsf : m * q + f = 2 * k := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => g x = x)
    rw [Finset.card_univ, hα] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := rfl
    rw [← hm, hs]
    omega
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul, Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at hm
    exact hg1 hm
  have h1 : f = 0 ∧ q ∣ k := by
    by_contra h
    obtain ⟨a, s, r, hr0, hrq, ha, hs, hk'⟩ := exists_split hq2 hm1 hk hsf h
    exact split_contra hinj hfix hq hg hr0 hrq (by rw [hm]; exact ha) hs hk'
  obtain ⟨hf0, b, hb⟩ := h1
  have hnofix : ∀ x, g x ≠ x := by
    intro x hx
    have hmem : x ∈ Finset.univ.filter (fun x => g x = x) := by simp [hx]
    have hpos : 0 < f := Finset.card_pos.2 ⟨x, hmem⟩
    omega
  refine ⟨hnofix, ⟨b, hb⟩, ?_⟩
  rw [hb, Nat.mul_div_cancel_left _ hq.pos]
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, mul_zero] at hb; omega
    · exact h0
  have hbq : (b - 1) * q + q = k := by
    rw [← add_one_mul, Nat.sub_add_cancel hb1, hb, mul_comm]
  -- `U`: `b - 1` whole cycles.
  obtain ⟨U, hU, -, hUc⟩ := exists_invariant_cycles hq hg (i := b - 1) (by omega)
  have hsym : IsSymm col k g id := fun A hA => hfix A hA
  set 𝓑 := Finset.univ.filter
    (fun B : Finset α => (B.card = k ∧ U ⊆ B) ∧ B.map g.toEmbedding = B) with h𝓑
  -- Claim A: `|𝓑| * q = k + q`.
  have hA : 𝓑.card * q = k + q := by
    set 𝓒 := 𝓑.image (· \ U) with h𝓒
    have hinjOn : Set.InjOn (· \ U) (𝓑 : Set (Finset α)) := by
      intro B1 h1 B2 h2 h12
      have hU1 := ((Finset.mem_filter.1 h1).2.1.2)
      have hU2 := ((Finset.mem_filter.1 h2).2.1.2)
      simp only at h12
      rw [← Finset.union_sdiff_of_subset hU1, h12, Finset.union_sdiff_of_subset hU2]
    have hC : ∀ C ∈ 𝓒, C.map g.toEmbedding = C ∧ C.card = q ∧ ∀ y ∈ C, y ∉ U := by
      intro C hC
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨-, ⟨hBc, hUB⟩, hBi⟩ := Finset.mem_filter.1 hB
      refine ⟨by rw [Finset.map_sdiff, hBi, hU], ?_, fun y hy => (Finset.mem_sdiff.1 hy).2⟩
      rw [Finset.card_sdiff_of_subset hUB, hBc, hUc]
      omega
    have hpd : (𝓒 : Set (Finset α)).PairwiseDisjoint id := by
      intro C1 h1 C2 h2 hne
      simp only [Function.onFun, id]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      apply hne
      obtain ⟨hC1i, hC1c, -⟩ := hC C1 h1
      obtain ⟨hC2i, hC2c, -⟩ := hC C2 h2
      have e1 := Finset.eq_of_subset_of_card_le (orbitSet_subset (q := q) hC1i hy1)
        (by rw [hC1c, card_orbitSet hq hg (hnofix y)])
      have e2 := Finset.eq_of_subset_of_card_le (orbitSet_subset (q := q) hC2i hy2)
        (by rw [hC2c, card_orbitSet hq hg (hnofix y)])
      rw [← e1, ← e2]
    have hcover : 𝓒.biUnion id = Uᶜ := by
      ext y
      simp only [Finset.mem_biUnion, id, Finset.mem_compl]
      constructor
      · rintro ⟨C, hC', hy⟩
        exact (hC C hC').2.2 y hy
      · intro hy
        have hdisj := orbitSet_disjoint (q := q) hU hy
        refine ⟨orbitSet g q y, Finset.mem_image.2 ⟨U ∪ orbitSet g q y, ?_, ?_⟩, ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, Finset.subset_union_left⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hUc, card_orbitSet hq hg (hnofix y)]
            exact hbq
          · rw [Finset.map_union, hU, orbitSet_invariant hq hg]
        · exact Finset.union_sdiff_cancel_left hdisj
        · simpa using pow_mem_orbitSet hq hg y 0
    have hcard := congrArg Finset.card hcover
    rw [Finset.card_biUnion hpd, Finset.card_compl, hα, hUc] at hcard
    simp only [id] at hcard
    rw [Finset.sum_congr rfl (fun C hC' => (hC C hC').2.1), Finset.sum_const, smul_eq_mul,
      Finset.card_image_of_injOn hinjOn] at hcard
    omega
  have h𝓑c : 𝓑.card = b + 1 := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    rw [hA, add_mul, one_mul, hb, mul_comm]
  -- Claim B: some color has no block in `𝓑`.
  have hbk : b * 2 ≤ b * q := Nat.mul_le_mul_left b hq2
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := 𝓑.image col) (t := Finset.univ) (by
      rw [Finset.card_univ, hκ]
      calc (𝓑.image col).card ≤ 𝓑.card := Finset.card_image_le
        _ < k + 1 := by rw [h𝓑c, hb, mul_comm]; omega)
  have hUk : U.card + 1 ≤ k := by omega
  set n : κ → ℕ := fun i => (Finset.univ.filter (fun B : Finset α =>
    (B.card = k ∧ col B = i ∧ U ⊆ B) ∧ B.map g.toEmbedding = B)).card with hn
  have hn0 : n i0 = 0 := by
    rw [hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro B - ⟨⟨hBc, hBi, hUB⟩, hBinv⟩
    exact hi0 (Finset.mem_image.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hBc, hUB⟩, hBinv⟩,
      hBi⟩)
  obtain ⟨L, hL, hL0⟩ := invariant_blocks_modEq hα hκ hinj hsym hg (i := i0) rfl hU hUk
  have hkU : 0 < k - U.card := by omega
  have hdiv : ∀ i, q ∣ n i := by
    intro i
    obtain ⟨L', hL', hLi⟩ := invariant_blocks_modEq hα hκ hinj hsym hg (i := i) rfl hU hUk
    have hLL : L' = L := Nat.eq_of_mul_eq_mul_right hkU (hL'.trans hL.symm)
    rw [hLL] at hLi
    have h0 : n i0 ≡ L [MOD q] := hL0
    rw [hn0] at h0
    exact Nat.dvd_of_mod_eq_zero (hLi.trans h0.symm)
  have hsum : 𝓑.card = ∑ i, n i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hn, h𝓑, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro B _
    tauto
  rw [← h𝓑c, hsum]
  exact Finset.dvd_sum (fun i _ => hdiv i)

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
lemma fix_pow (hfix : ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = col A) (n : ℕ)
    (A : Finset α) (hA : A.card = k) : col (A.map (g ^ n).toEmbedding) = col A := by
  rw [← iterate_map_perm]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hfix _ (by rw [iterate_map_perm, Finset.card_map, hA]), ih]

/-- If no prime `q ∣ k` satisfies `q ∣ k / q + 1`, every permutation that preserves every color
class is the identity. -/
theorem color_fixing_trivial (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hk : 2 ≤ k) (hinj : ExtInj col k)
    (hkq : ∀ q, q.Prime → q ∣ k → ¬ q ∣ k / q + 1)
    (hfix : ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = col A) : g = 1 := by
  by_contra hg1
  have hord : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hord
  have hord0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  set h := g ^ (orderOf g / p) with hh
  have hho : orderOf h = p := orderOf_pow_orderOf_div hord0 hpd
  have hhp : h ^ p = 1 := by rw [← hho]; exact pow_orderOf_eq_one h
  have hh1 : h ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hho
    exact hp.one_lt.ne hho
  obtain ⟨-, hpk, hpk'⟩ := color_fixing_prime hα hκ hk hinj (fix_pow hfix _) hp hhp hh1
  exact hkq p hp hpk hpk'

end General

/-- **Section 2, k = 16.** For a coloring with property `P(16)`, every permutation of the points
that preserves every color class is the identity. -/
theorem color_fixing_k16
    (c : {s : Finset (Fin (2 * 16)) // s.card = 16} → Fin (16 + 1))
    (hc : ∀ A : Finset (Fin (2 * 16)), A.card = 16 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 16)) // s.card = 16} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (16 + 1))))
    (g : Equiv.Perm (Fin (2 * 16)))
    (hfix : ∀ A : Finset (Fin (2 * 16)), A.card = 16 →
      colExt c (A.map g.toEmbedding) = colExt c A) : g = 1 := by
  refine color_fixing_trivial (by simp) (by simp) (by norm_num) (extInj_of_property hc) ?_ hfix
  intro q hq hq16 hq'
  have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 4) (by norm_num; exact hq16)
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2
  subst hq2
  norm_num at hq'

end Erdos835
