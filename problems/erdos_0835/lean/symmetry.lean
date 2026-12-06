module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import problems.erdos_0835.lean.coloring

/-!
# Erdős #835: fixed points of a symmetry carry a smaller Steiner system

Section 14 of `research_notes.md`. A *symmetry* of a coloring `col` of the `k`-subsets of a
`2k`-set is a permutation `g` of the points together with a map `γ` on colors such that
`col (g A) = γ (col A)` for every `k`-set `A`.

* `fixedColors_eq_image_ext`, `fixedColors_card_ext`: for a `g`-invariant `(k-1)`-set `W`,
  the colors fixed by `γ` are exactly the colors of the extensions `W ∪ {x}` by points `x`
  fixed by `g`, and their number equals the number of fixed points outside `W`.
* `fixedColors_card_del`: for a `g`-invariant `(k+1)`-set `K`, the number of colors fixed by
  `γ` equals the number of fixed points in `K`.
* `fixed_points_steiner`: if `I` is a `g`-invariant set of non-fixed points with
  `|I| + s = k`, `1 ≤ s` and `s + 1 ≤ e` (the number of fixed points), then `e = 2s`, exactly
  `s + 1` colors are fixed, and each fixed color induces a Steiner system `S(s-1, s, 2s)` on the
  fixed points (`S ↦ col (I ∪ S)`).
* `symmetry_order_five`: at `k = 18`, a symmetry with `g ^ 5 = 1` does not have exactly
  6 fixed points (it would give an `S(2, 3, 6)`). This is Corollary 14.2.
-/

@[expose] public section

namespace Erdos835

open Finset

section General

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- A Steiner system `S(1, 2, v)` needs `v` even: its blocks partition the points into pairs. -/
theorem even_of_isSteiner_one_two {S : Finset (Finset α)} (h : IsSteiner S 1 2) :
    Even (Fintype.card α) := by
  obtain ⟨hcard, huniq⟩ := h
  have hdisj : (S : Set (Finset α)).PairwiseDisjoint id := by
    intro B hB B' hB' hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨_, _, hu⟩ := huniq {x} (Finset.card_singleton x)
    exact hne ((hu B ⟨hB, by simpa using hx⟩).trans (hu B' ⟨hB', by simpa using hx'⟩).symm)
  have huniv : S.biUnion id = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    obtain ⟨B, ⟨hB, hxB⟩, _⟩ := huniq {x} (Finset.card_singleton x)
    exact Finset.mem_biUnion.2 ⟨B, hB, by simpa using hxB⟩
  have := Finset.card_biUnion hdisj
  rw [huniv, Finset.card_univ] at this
  rw [this, Finset.sum_congr rfl (fun B hB => show (id B).card = 2 from hcard B hB),
    Finset.sum_const, smul_eq_mul]
  exact ⟨S.card, by ring⟩

variable (col : Finset α → κ) (k : ℕ) (g : Equiv.Perm α) (γ : κ → κ)

/-- The extensions of a `(k-1)`-set have pairwise distinct colors. -/
def ExtInj : Prop :=
  ∀ U : Finset α, U.card + 1 = k → ∀ x y, x ∉ U → y ∉ U →
    col (insert x U) = col (insert y U) → x = y

/-- `(g, γ)` is a symmetry of `col` on `k`-sets. -/
def IsSymm : Prop :=
  ∀ A : Finset α, A.card = k → col (A.map g.toEmbedding) = γ (col A)

variable {col k g γ}

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
lemma not_mem_of_invariant [DecidableEq α] {W : Finset α} (hW : W.map g.toEmbedding = W) {x : α}
    (hx : x ∉ W) : g x ∉ W := by
  intro h
  rw [← hW] at h
  obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 h
  have : y = x := g.injective hyx
  exact hx (this ▸ hy)

/-- For a `g`-invariant `(k-1)`-set `W`, the colors fixed by `γ` are the colors of the
extensions of `W` by fixed points of `g`. -/
theorem fixedColors_eq_image_ext (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ)
    {W : Finset α} (hW : W.map g.toEmbedding = W) (hWc : W.card + 1 = k) :
    Finset.univ.filter (fun i => γ i = i) =
      (Wᶜ.filter (fun x => g x = x)).image (fun x => col (insert x W)) := by
  set e : α → κ := fun x => col (insert x W) with he
  have einj : Set.InjOn e (Wᶜ : Finset α) := fun x hx y hy hxy =>
    hinj W hWc x y (Finset.mem_compl.1 hx) (Finset.mem_compl.1 hy) hxy
  have hsurj : Wᶜ.image e = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn einj, Finset.card_compl, hα, hκ]
    omega
  have key : ∀ x ∈ Wᶜ, γ (e x) = e (g x) := by
    intro x hx
    have hxW := Finset.mem_compl.1 hx
    have hc : (insert x W).card = k := by rw [Finset.card_insert_of_notMem hxW]; omega
    rw [he, ← hsym _ hc, Finset.map_insert, hW]
    rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hsurj ▸ Finset.mem_univ i)
  have hgx : g x ∈ Wᶜ := Finset.mem_compl.2 (not_mem_of_invariant hW (Finset.mem_compl.1 hx))
  constructor
  · intro hfix
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    exact einj hgx hx ((key x hx).symm.trans hfix)
  · rintro ⟨y, ⟨hy, hyfix⟩, hyx⟩
    have : y = x := einj hy hx hyx
    subst this
    rw [key y hy, hyfix]

/-- For a `g`-invariant `(k-1)`-set `W`, the number of colors fixed by `γ` equals the number of
fixed points of `g` outside `W`. -/
theorem fixedColors_card_ext (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ)
    {W : Finset α} (hW : W.map g.toEmbedding = W) (hWc : W.card + 1 = k) :
    (Finset.univ.filter (fun i => γ i = i)).card = (Wᶜ.filter (fun x => g x = x)).card := by
  rw [fixedColors_eq_image_ext hα hκ hinj hsym hW hWc, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  exact hinj W hWc x y (Finset.mem_compl.1 (Finset.mem_filter.1 hx).1)
    (Finset.mem_compl.1 (Finset.mem_filter.1 hy).1) hxy

omit [Fintype α] in
/-- For a `g`-invariant `(k+1)`-set `K`, the number of colors fixed by `γ` equals the number of
fixed points of `g` in `K`. -/
theorem fixedColors_card_del (hκ : Fintype.card κ = k + 1) (hk : 1 ≤ k)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ)
    {K : Finset α} (hK : K.map g.toEmbedding = K) (hKc : K.card = k + 1) :
    (Finset.univ.filter (fun i => γ i = i)).card = (K.filter (fun x => g x = x)).card := by
  set d : α → κ := fun x => col (K.erase x) with hd
  have dinj : Set.InjOn d (K : Finset α) := by
    intro x hx y hy hxy
    by_contra hne
    set U := (K.erase x).erase y with hU
    have hyU : y ∉ U := by simp [hU]
    have hxU : x ∉ U := by simp [hU]
    have hUc : U.card + 1 = k := by
      rw [hU, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_coe.1 hx)]
      · omega
      · exact Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_coe.1 hy⟩
    have e1 : K.erase x = insert y U := by
      rw [hU, Finset.insert_erase]
      exact Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_coe.1 hy⟩
    have e2 : K.erase y = insert x U := by
      rw [hU, Finset.erase_right_comm, Finset.insert_erase]
      exact Finset.mem_erase.2 ⟨hne, Finset.mem_coe.1 hx⟩
    have := hinj U hUc y x hyU hxU (by rw [← e1, ← e2]; exact hxy)
    exact hne this.symm
  have hsurj : K.image d = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn dinj, hKc, hκ]
  have key : ∀ x ∈ K, γ (d x) = d (g x) := by
    intro x hx
    have hc : (K.erase x).card = k := by rw [Finset.card_erase_of_mem hx]; omega
    rw [hd, ← hsym _ hc, Finset.map_erase, hK]
    rfl
  have hgK : ∀ x ∈ K, g x ∈ K := by
    intro x hx
    rw [← hK]
    exact Finset.mem_map_of_mem _ hx
  have himg : Finset.univ.filter (fun i => γ i = i) = (K.filter (fun x => g x = x)).image d := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hsurj ▸ Finset.mem_univ i)
    constructor
    · intro hfix
      exact ⟨x, ⟨hx, dinj (hgK x hx) hx ((key x hx).symm.trans hfix)⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyfix⟩, hyx⟩
      have : y = x := dinj hy hx hyx
      subst this
      rw [key y hy, hyfix]
  rw [himg, Finset.card_image_of_injOn]
  exact fun x hx y hy hxy => dinj (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 hxy

omit [Fintype α] [Fintype κ] in
lemma map_union_fixed {I U : Finset α} (hI : I.map g.toEmbedding = I)
    (hU : ∀ x ∈ U, g x = x) : (I ∪ U).map g.toEmbedding = I ∪ U := by
  rw [Finset.map_union, hI]
  congr 1
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hU y hy]
  · intro hx
    exact ⟨x, hx, hU x hx⟩

/-- **Proposition 14.1** (Steiner form). Let `I` be a `g`-invariant set of points not fixed by
`g`, with `|I| + s = k`, `1 ≤ s` and `s + 1 ≤ e`, where `e` is the number of fixed points.
Then `e = 2s`, exactly `s + 1` colors are fixed by `γ`, and for every fixed color `i` the
`s`-sets `S` of fixed points with `col (I ∪ S) = i` form a Steiner system `S(s-1, s, 2s)`. -/
theorem fixed_points_steiner (hα : Fintype.card α = 2 * k) (hκ : Fintype.card κ = k + 1)
    (hinj : ExtInj col k) (hsym : IsSymm col k g γ)
    {I : Finset α} (hI : I.map g.toEmbedding = I) (hInf : ∀ x ∈ I, g x ≠ x)
    {s : ℕ} (hs : I.card + s = k) (hs1 : 1 ≤ s)
    (hse : s + 1 ≤ (Finset.univ.filter (fun x => g x = x)).card) :
    (Finset.univ.filter (fun x => g x = x)).card = 2 * s ∧
      (Finset.univ.filter (fun i => γ i = i)).card = s + 1 ∧
      ∀ i, γ i = i → SteinerExists (s - 1) s (2 * s) := by
  set F := Finset.univ.filter (fun x => g x = x) with hF
  have hIF : Disjoint I F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    exact hInf x hx (Finset.mem_filter.1 hxF).2
  -- invariant (k+1)-set: I and s+1 fixed points
  obtain ⟨S', hS'F, hS'c⟩ := Finset.exists_subset_card_eq (s := F) hse
  have hfix_of_F : ∀ {T : Finset α}, T ⊆ F → ∀ x ∈ T, g x = x :=
    fun hT x hx => (Finset.mem_filter.1 (hT hx)).2
  have hK := fixedColors_card_del hκ (by omega) hinj hsym (map_union_fixed hI (hfix_of_F hS'F))
    (by rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hS'F hIF)]; omega)
  have hKF : ((I ∪ S').filter (fun x => g x = x)) = S' := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hfx⟩
      · exact absurd hfx (hInf x hx)
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hfix_of_F hS'F x hx⟩
  rw [hKF, hS'c] at hK
  -- the general (k-1)-level statement
  have level : ∀ T : Finset α, T ⊆ F → T.card + 1 = s →
      (I ∪ T).map g.toEmbedding = I ∪ T ∧ (I ∪ T).card + 1 = k ∧
      (I ∪ T)ᶜ.filter (fun x => g x = x) = F \ T := by
    intro T hTF hTc
    refine ⟨map_union_fixed hI (hfix_of_F hTF), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hTF hIF)]; omega
    · ext x
      simp only [hF, Finset.mem_filter, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and, not_or]
      constructor
      · rintro ⟨⟨_, hxT⟩, hfx⟩
        exact ⟨hfx, hxT⟩
      · rintro ⟨hfx, hxT⟩
        exact ⟨⟨fun hxI => hInf x hxI hfx, hxT⟩, hfx⟩
  obtain ⟨T0, hT0F, hT0c⟩ := Finset.exists_subset_card_eq (s := F) (n := s - 1) (by omega)
  obtain ⟨hW0, hW0c, hW0F⟩ := level T0 hT0F (by omega)
  have hW := fixedColors_card_ext hα hκ hinj hsym hW0 hW0c
  rw [hW0F, Finset.card_sdiff_of_subset hT0F, hT0c] at hW
  have he : F.card = 2 * s := by omega
  refine ⟨he, hK, fun i hi => ?_⟩
  -- the Steiner system on the fixed points
  classical
  let Fx := {x // x ∈ F}
  let emb : Fx ↪ α := Function.Embedding.subtype _
  let blocks : Finset (Finset Fx) :=
    (Finset.univ : Finset (Finset Fx)).filter (fun S => S.card = s ∧ col (I ∪ S.map emb) = i)
  have hFx : Fintype.card Fx = 2 * s := by simp [Fx, he]
  refine steinerExists_of_equiv (α := Fx) (S := blocks) ⟨fun B hB => (Finset.mem_filter.1 hB).2.1,
    fun T hT => ?_⟩ hFx
  set Tv := T.map emb with hTv
  have hTvF : Tv ⊆ F := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  obtain ⟨hW1, hW1c, hW1F⟩ := level Tv hTvF (by rw [hTv, Finset.card_map, hT]; omega)
  have himg := fixedColors_eq_image_ext hα hκ hinj hsym hW1 hW1c
  rw [hW1F] at himg
  have hi' : i ∈ Finset.univ.filter (fun i => γ i = i) := by simp [hi]
  rw [himg] at hi'
  obtain ⟨y, hy, hyi⟩ := Finset.mem_image.1 hi'
  obtain ⟨hyF, hyT⟩ := Finset.mem_sdiff.1 hy
  have hyT' : (⟨y, hyF⟩ : Fx) ∉ T := fun h => hyT (Finset.mem_map_of_mem emb h)
  have hins : ∀ z : Fx, z ∉ T → I ∪ (insert z T).map emb = insert z.1 (I ∪ Tv) := by
    intro z _
    rw [Finset.map_insert, hTv]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  refine ⟨insert ⟨y, hyF⟩ T, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
    Finset.subset_insert _ _⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hyT', hT]; omega
  · rw [hins _ hyT']; exact hyi
  · rintro B ⟨hB, hTB⟩
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    obtain ⟨z, hzT, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hTB, by omega⟩
    rw [hins z hzT] at hBi
    have hzW : z.1 ∉ I ∪ Tv := by
      simp only [Finset.mem_union, not_or]
      refine ⟨fun h => hInf z.1 h (Finset.mem_filter.1 z.2).2, fun h => hzT ?_⟩
      obtain ⟨w, hw, hwz⟩ := Finset.mem_map.1 h
      rwa [Subtype.ext hwz] at hw
    have hyW : y ∉ I ∪ Tv := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hInf y h (Finset.mem_filter.1 hyF).2, hyT⟩
    have := hinj _ hW1c z.1 y hzW hyW (hBi.trans hyi.symm)
    have : z = ⟨y, hyF⟩ := Subtype.ext this
    rw [this]

/-- A permutation with `g ^ q = 1`, `q` prime, moves a multiple of `q` points. -/
theorem card_support_eq_mul {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) :
    ∃ n, g.support.card = n * q := by
  refine ⟨g.cycleFactorsFinset.card, ?_⟩
  have hcq : ∀ c ∈ g.cycleFactorsFinset, c.support.card = q := by
    intro c hc
    have hm : c.support.card ∈ g.cycleType := by
      rw [Equiv.Perm.cycleType_def]
      exact Multiset.mem_map.2 ⟨c, hc, rfl⟩
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hm
    have hd : c.support.card ∣ q :=
      (Equiv.Perm.dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one hg)
    rcases (Nat.dvd_prime hq).1 hd with h | h
    · omega
    · exact h
  rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def, Function.comp_def,
    ← Finset.sum_eq_multiset_sum, Finset.sum_congr rfl hcq, Finset.sum_const, smul_eq_mul]

/-- A permutation with `g ^ q = 1`, `q` prime, has a `g`-invariant set of `i * q` non-fixed
points whenever `i * q` is at most the number of non-fixed points (a union of `i` cycles). -/
theorem exists_invariant_cycles {q : ℕ} (hq : q.Prime) (hg : g ^ q = 1) {i : ℕ}
    (hi : i * q ≤ g.support.card) :
    ∃ I : Finset α, I.map g.toEmbedding = I ∧ (∀ x ∈ I, g x ≠ x) ∧ I.card = i * q := by
  set C := g.cycleFactorsFinset with hC
  have hcq : ∀ c ∈ C, c.support.card = q := by
    intro c hc
    have hm : c.support.card ∈ g.cycleType := by
      rw [Equiv.Perm.cycleType_def]
      exact Multiset.mem_map.2 ⟨c, hc, rfl⟩
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hm
    have hd : c.support.card ∣ q :=
      (Equiv.Perm.dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one hg)
    rcases (Nat.dvd_prime hq).1 hd with h | h
    · omega
    · exact h
  have hsum : g.support.card = C.card * q := by
    rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def, Function.comp_def,
      ← Finset.sum_eq_multiset_sum, Finset.sum_congr rfl hcq, Finset.sum_const, smul_eq_mul]
  have hiC : i ≤ C.card := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd h hq.ne_zero
    · exact Nat.le_of_mul_le_mul_right (hsum ▸ hi) h
  obtain ⟨T, hTC, hTc⟩ := Finset.exists_subset_card_eq hiC
  have hdisj : (T : Set (Equiv.Perm α)).PairwiseDisjoint Equiv.Perm.support := by
    intro c hc d hd hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint g (hTC hc) (hTC hd) hne).disjoint_support
  have hmem : ∀ c ∈ T, ∀ x ∈ c.support, g x = c x := fun c hc x hx =>
    ((Equiv.Perm.mem_cycleFactorsFinset_iff.1 (hTC hc)).2 x hx).symm
  refine ⟨T.biUnion Equiv.Perm.support, ?_, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
    refine Finset.mem_biUnion.2 ⟨c, hc, ?_⟩
    simp only [Equiv.toEmbedding_apply]
    rw [hmem c hc x hxc]
    exact Equiv.Perm.apply_mem_support.2 hxc
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
    rw [hmem c hc x hxc]
    exact Equiv.Perm.mem_support.1 hxc
  · rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun c hc => hcq c (hTC hc)),
      Finset.sum_const, smul_eq_mul, hTc]

end General

/-- The extensions of a `(k-1)`-set have distinct colors under `Property`-style colorings. -/
theorem extInj_of_property {k : ℕ}
    {c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1)}
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k+1)))) :
    ExtInj (colExt c) k := by
  intro U hU x y hx hy hxy
  by_contra hne
  have h1 : (insert x U).card = k := by rw [Finset.card_insert_of_notMem hx]; omega
  have h2 : (insert y U).card = k := by rw [Finset.card_insert_of_notMem hy]; omega
  refine colExt_ne hc h1 h2 ?_ ?_ hxy
  · intro h
    have : x ∈ insert y U := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact hne h
    · exact hx h
  · have : insert x U ∪ insert y U = insert x (insert y U) := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy]
    · omega
    · simp only [Finset.mem_insert, not_or]; exact ⟨hne, hx⟩

/-- **Corollary 14.2.** A coloring with property `P(18)` has no symmetry `(g, γ)` with
`g ^ 5 = 1` and exactly 6 fixed points: three of its 5-cycles and the fixed points would give a
Steiner system `S(2, 3, 6)`. -/
theorem symmetry_order_five
    (c : {s : Finset (Fin (2 * 18)) // s.card = 18} → Fin (18 + 1))
    (hc : ∀ A : Finset (Fin (2 * 18)), A.card = 18 + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * 18)) // s.card = 18} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (18 + 1))))
    (g : Equiv.Perm (Fin (2 * 18))) (γ : Fin (18 + 1) → Fin (18 + 1))
    (hsym : IsSymm (colExt c) 18 g γ) (hg : g ^ 5 = 1) :
    (Finset.univ.filter (fun x => g x = x)).card ≠ 6 := by
  intro h6
  have hsupp : g.support.card = 30 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * 18))))
      (fun x => g x = x)
    rw [h6, Finset.card_univ, Fintype.card_fin] at this
    have hs : g.support = Finset.univ.filter (fun x => ¬ g x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hs]; omega
  obtain ⟨I, hI, hInf, hIc⟩ := exists_invariant_cycles (g := g) (q := 5) Nat.prime_five hg
    (i := 3) (by omega)
  -- some color is fixed: there are 4 of them
  obtain ⟨-, hf, hst⟩ := fixed_points_steiner (col := colExt c) (by simp) (by simp)
    (extInj_of_property hc) hsym hI hInf (s := 3) (by omega) (by omega) (by omega)
  obtain ⟨i, hi⟩ : (Finset.univ.filter (fun i => γ i = i)).Nonempty := by
    rw [← Finset.card_pos, hf]; omega
  obtain ⟨S, hS⟩ := steinerExists_derived (t := 1) (K := 2) (v := 5)
    (hst i (Finset.mem_filter.1 hi).2)
  have := even_of_isSteiner_one_two hS
  rw [Fintype.card_fin] at this
  exact absurd this (by decide)

end Erdos835
