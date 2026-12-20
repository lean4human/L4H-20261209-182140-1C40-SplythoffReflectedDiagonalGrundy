import Target
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open Finset
open scoped Classical

def noSmallerPartner (R : ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ∀ y < x, ¬ R x y

noncomputable def lowIndices (R : ℕ → ℕ → Prop) (N : ℕ) : Finset ℕ :=
  (range N).filter (noSmallerPartner R)

noncomputable def highIndices (R : ℕ → ℕ → Prop) (N : ℕ) : Finset ℕ :=
  (range N).filter fun x => ¬ noSmallerPartner R x

theorem lowIndices_mono (R : ℕ → ℕ → Prop) {M N : ℕ} (h : M ≤ N) :
    lowIndices R M ⊆ lowIndices R N := by
  intro x hx
  simp only [lowIndices, mem_filter, mem_range] at hx ⊢
  exact ⟨hx.1.trans_le h, hx.2⟩

theorem low_high_partition (R : ℕ → ℕ → Prop) (N : ℕ) :
    (lowIndices R N).card + (highIndices R N).card = N := by
  simpa only [lowIndices, highIndices, card_range] using
    card_filter_add_card_filter_not (s := range N) (noSmallerPartner R)

noncomputable def earlierPartner (R : ℕ → ℕ → Prop) (x : ℕ) : ℕ :=
  if h : ∃ y < x, R x y then h.choose else 0

theorem earlierPartner_spec {R : ℕ → ℕ → Prop} {x : ℕ} (h : ¬ noSmallerPartner R x) :
    earlierPartner R x < x ∧ R x (earlierPartner R x) := by
  have hex : ∃ y < x, R x y := by
    by_contra! h'
    exact h h'
  simp only [earlierPartner, dite_eq_left hex]
  exact hex.choose_spec

theorem high_card_le_unpaired_low {R : ℕ → ℕ → Prop} (hsym : ∀ ⦃x y⦄, R x y → R y x)
    (hunique : ∀ x y z, R x y → R x z → y = z)
    (N : ℕ) (F : Finset ℕ)
    (hF : ∀ x ∈ F, ∀ y < N, ¬ R x y) :
    (highIndices R N).card ≤ (lowIndices R N \ F).card := by
  refine card_le_card_of_injOn (earlierPartner R) ?_ ?_
  · intro x hx
    change x ∈ highIndices R N at hx
    have hx' : x < N ∧ ¬ noSmallerPartner R x := by
      simpa only [highIndices, mem_filter, mem_range] using hx
    have hspec := earlierPartner_spec hx'.2
    have hs := hsym hspec.2
    apply mem_sdiff.mpr
    refine ⟨?_,fun hy => hF _ hy x hx'.1 hs⟩
    refine mem_filter.mpr ⟨mem_range.mpr (hspec.1.trans hx'.1),?_⟩
    intro z hz hzR
    have he := hunique _ _ _ hzR hs
    omega
  · intro x hx y hy he
    have hx' : ¬ noSmallerPartner R x := (mem_filter.mp hx).2
    have hy' : ¬ noSmallerPartner R y := (mem_filter.mp hy).2
    have hxR := hsym (earlierPartner_spec hx').2
    have hyR := hsym (earlierPartner_spec hy').2
    rw [← he] at hyR
    exact hunique _ _ _ hxR hyR

theorem low_card_le_high_add {R : ℕ → ℕ → Prop} {d A : ℕ}
    (hshift : ∀ n ≥ A, noSmallerPartner R n → ¬ noSmallerPartner R (n+d)) (N : ℕ) :
    (lowIndices R N).card ≤ (highIndices R N).card + (A+d) := by
  let L := lowIndices R N
  let V := L.filter fun n => A ≤ n ∧ n+d < N
  have hV : V.card ≤ (highIndices R N).card := by
    refine card_le_card_of_injOn (fun x => x+d) ?_ ?_
    · intro x hx
      have ha : x ∈ L ∧ A ≤ x ∧ x+d < N := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr ha.2.2, hshift x ha.2.1 (mem_filter.mp ha.1).2⟩
    · intro x _ y _ h
      change x+d = y+d at h
      omega
  have hsub : L \ V ⊆ range A ∪ Ico (N-d) N := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    have hN : x < N := mem_range.mp (mem_filter.mp hx).1
    by_cases hA : x < A
    · exact mem_union_left _ (mem_range.mpr hA)
    · have hlow : ¬ x+d < N := fun h => hn (mem_filter.mpr ⟨hx, by omega, h⟩)
      exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hN⟩)
  have hbad := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range, Nat.card_Ico] at hbad
  have hcount := card_sdiff_add_card_eq_card (filter_subset (fun n => A ≤ n ∧ n+d < N) L)
  change (L \ V).card + V.card = L.card at hcount
  change L.card ≤ _
  omega

theorem long_partners_obstruct_shift {R : ℕ → ℕ → Prop} (hsym : ∀ ⦃x y⦄, R x y → R y x)
    (hunique : ∀ x y z, R x y → R x z → y = z)
    (hgap : ∀ W : ℕ, ∃ M : ℕ, ∀ x ≥ M, ∀ y ≥ x, y-x < W → ¬ R x y)
    (d A : ℕ)
    (hshift : ∀ n ≥ A, noSmallerPartner R n → ¬ noSmallerPartner R (n+d)) :
    False := by
  let C := A+d
  let W := 3*C+1
  obtain ⟨M,hM⟩ := hgap W
  let N := M+W
  let F := lowIndices R N \ lowIndices R M
  have hF : ∀ x ∈ F, ∀ y < N, ¬ R x y := by
    intro x hx y hy hyR
    obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
    have hxlo := (mem_filter.mp hx).2
    have hxm : M ≤ x := by
      by_contra! h
      exact hm (mem_filter.mpr ⟨mem_range.mpr h,hxlo⟩)
    have hxy : x ≤ y := by
      by_contra! h
      exact hxlo y h hyR
    exact hM x hxm y hxy (by unfold N at hy; omega) hyR
  have hwcount := card_sdiff_add_card_eq_card (lowIndices_mono R (show M ≤ N by unfold N; omega))
  have hspl : F.card + (lowIndices R M).card = (lowIndices R N).card := hwcount
  have hb : (highIndices R N).card + F.card ≤ (lowIndices R N).card := by
    have h := high_card_le_unpaired_low hsym hunique N F hF
    have he : (lowIndices R N \ F).card + F.card = (lowIndices R N).card :=
      card_sdiff_add_card_eq_card (sdiff_subset : F ⊆ lowIndices R N)
    omega
  have hsM := low_card_le_high_add hshift M
  have hsN := low_card_le_high_add hshift N
  have hMpart := low_high_partition R M
  have hNpart := low_high_partition R N
  change (lowIndices R M).card ≤ (highIndices R M).card + C at hsM
  change (lowIndices R N).card ≤ (highIndices R N).card + C at hsN
  have hC : F.card ≤ C := by omega
  have hW : N = M + (3*C+1) := rfl
  omega

open Finset SplythoffReflectedDiagonal

private theorem mex_not_mem (s : Finset ℕ) : mex s ∉ s := by
  have h : mex s ∈ Finset.range (s.card + 1) \ s := by
    unfold mex
    exact min'_mem _ _
  exact (mem_sdiff.mp h).2

private theorem mem_of_lt_mex {s : Finset ℕ} {v : ℕ} (h : v < mex s) : v ∈ s := by
  have hm : mex s ∈ Finset.range (s.card + 1) \ s := by
    unfold mex
    exact min'_mem _ _
  by_contra hn
  have hmem : v ∈ Finset.range (s.card + 1) \ s :=
    mem_sdiff.mpr ⟨mem_range.mpr (h.trans (mem_range.mp (mem_sdiff.mp hm).1)), hn⟩
  have hle := min'_le _ v hmem
  exact not_le_of_gt h hle

private theorem move_components {p q : ℕ × ℕ} (h : move p q) :
    q.1 ≤ max p.1 p.2 ∧ q.2 ≤ max p.1 p.2 := by
  have h₁ := le_max_left p.1 p.2
  have h₂ := le_max_right p.1 p.2
  rcases h with h | h | ⟨k, hpos, hmin, he⟩ | h
  · omega
  · omega
  · rw [he]
    constructor <;> omega
  · omega

private theorem mem_followers_iff {p q : ℕ × ℕ} : q ∈ followers p ↔ move p q := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    obtain ⟨h₁, h₂⟩ := move_components h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩, h⟩

private noncomputable def followerValues (x y : ℕ) : Finset ℕ :=
  (((followers (x,y)).attach.toList).map fun q => grundy q.val.1 q.val.2).toFinset

private theorem grundy_mex (x y : ℕ) : grundy x y = mex (followerValues x y) :=
  grundy.eq_1 x y

private theorem mem_followerValues {x y g : ℕ} :
    g ∈ followerValues x y ↔ ∃ q : ℕ × ℕ, move (x,y) q ∧ grundy q.1 q.2 = g := by
  simp only [followerValues, List.mem_toFinset, List.mem_map, mem_toList, mem_attach, true_and]
  constructor
  · rintro ⟨q, h⟩
    exact ⟨q.val, mem_followers_iff.mp q.property, h⟩
  · rintro ⟨q, h, he⟩
    exact ⟨⟨q, mem_followers_iff.mpr h⟩, he⟩

private theorem move_grade_ne {x y : ℕ} {q : ℕ × ℕ} (h : move (x,y) q) :
    grundy q.1 q.2 ≠ grundy x y := by
  intro he
  exact mex_not_mem _ (grundy_mex x y ▸ mem_followerValues.mpr ⟨q,h,he⟩)

private theorem move_decrease {p q : ℕ × ℕ} (h : move p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with h | h | ⟨k, hpos, hmin, he⟩ | h
  · omega
  · omega
  · rw [he]
    omega
  · omega

private theorem move_swap {p q : ℕ × ℕ} (h : move p q) : move p.swap q.swap := by
  rcases h with h | h | ⟨k, hpos, hmin, he⟩ | h
  · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
  · exact Or.inl ⟨h.2,h.1⟩
  · exact Or.inr (Or.inr (Or.inl ⟨k, hpos, by simpa [min_comm] using hmin, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr (by simpa [min_comm,max_comm,add_comm] using h)))

private theorem grundy_symmetric (x y : ℕ) : grundy x y = grundy y x := by
  let motive (n : ℕ) := ∀ x y : ℕ, x + y = n → grundy x y = grundy y x
  have H : ∀ n, motive n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hxy
      rw [grundy_mex, grundy_mex]
      congr 1
      ext g
      simp only [mem_followerValues]
      constructor
      · rintro ⟨q,hq,hg⟩
        have hs := ih (q.1+q.2) (by have := move_decrease hq; omega) q.1 q.2 rfl
        exact ⟨q.swap, move_swap hq, hs.symm.trans hg⟩
      · rintro ⟨q,hq,hg⟩
        have hs := ih (q.1+q.2) (by have := move_decrease hq; omega) q.1 q.2 rfl
        exact ⟨q.swap, move_swap hq, hs.symm.trans hg⟩
  exact H (x+y) x y rfl

private theorem row_injective (x : ℕ) : Function.Injective (grundy x) := by
  intro y z h
  rcases lt_trichotomy y z with hyz | hyz | hyz
  · exact False.elim (move_grade_ne (x := x) (y := z) (q := (x,y)) (Or.inr (Or.inl ⟨rfl,hyz⟩)) h)
  · exact hyz
  · exact False.elim (move_grade_ne (x := x) (y := y) (q := (x,z)) (Or.inr (Or.inl ⟨rfl,hyz⟩)) h.symm)

private theorem fixedOffset_injective (d : ℕ) :
    Function.Injective (fun x => grundy x (x+d)) := by
  have hne (x y : ℕ) (hxy : x < y) : grundy x (x+d) ≠ grundy y (y+d) := by
    apply move_grade_ne (x := y) (y := y+d) (q := (x,x+d))
    exact Or.inr (Or.inr (Or.inl ⟨y-x, by omega, by omega, by congr <;> omega⟩))
  intro x y h
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact False.elim (hne _ _ hxy h)
  · exact hxy
  · exact False.elim (hne _ _ hxy h.symm)

private theorem noLateShortPair (g W : ℕ) :
    ∃ M, ∀ x ≥ M, ∀ y ≥ x, y-x < W → grundy x y ≠ g := by
  classical
  let first (r : Fin W) :=
    if h : ∃ x : ℕ, grundy x (x+r.val) = g then h.choose else 0
  let M := (univ : Finset (Fin W)).sup first + 1
  refine ⟨M, ?_⟩
  intro x hx y hy hw hgrade
  let r : Fin W := ⟨y-x, hw⟩
  have hy' : x+r.val = y := by dsimp [r]; omega
  have hg : grundy x (x+r.val) = g := hy' ▸ hgrade
  have hex : ∃ u : ℕ, grundy u (u+r.val) = g := ⟨x, hg⟩
  have hf : grundy (first r) (first r+r.val) = g := by
    simpa only [first, dite_eq_left hex] using hex.choose_spec
  have heq : first r = x := fixedOffset_injective r.val (hf.trans hg.symm)
  have hle : first r ≤ (univ : Finset (Fin W)).sup first := le_sup (f := first) (mem_univ r)
  unfold M at hx
  omega

private def CoveredAt (d g : ℕ) : Prop :=
  ∃ x y : ℕ, x ≤ y ∧ (y = x+d ∨ x+y=d) ∧ grundy x y = g

private theorem coverage_followers {d j x y n : ℕ} (hx : x ≤ y)
    (hxy : y = x+d ∨ x+y=d) (hval : grundy x y = j) (hn : x < n) (hpos : 0 < n) :
    j ∈ followerValues n (n+d) := by
  apply mem_followerValues.mpr
  refine ⟨(x,y),?_,hval⟩
  rcases hxy with hdiag | href
  · exact Or.inr (Or.inr (Or.inl ⟨n-x, by omega, by omega, by congr <;> omega⟩))
  · exact Or.inr (Or.inr (Or.inr (by dsimp; omega)))

private theorem missed_g_gives_shift {d g : ℕ} (hmiss : ¬ CoveredAt d g)
    (hbelow : ∀ j < g, CoveredAt d j) :
    ∃ A, ∀ n ≥ A,
      noSmallerPartner (fun x y => grundy x y = g) n →
      ¬ noSmallerPartner (fun x y => grundy x y = g) (n+d) := by
  classical
  let first (j : Fin g) : ℕ := (hbelow j j.isLt).choose
  obtain ⟨M,hM⟩ := noLateShortPair g d
  let A := max M ((univ : Finset (Fin g)).sup first + 1)
  refine ⟨A, ?_⟩
  intro n hn hlow hhigh
  have hA₁ : M ≤ n := (le_max_left _ _).trans hn
  have hA₂ : (univ : Finset (Fin g)).sup first + 1 ≤ n := (le_max_right _ _).trans hn
  have lower (j : ℕ) (hj : j < g) : j ∈ followerValues n (n+d) := by
    let jj : Fin g := ⟨j,hj⟩
    obtain ⟨y, hy, hpos, hvalue⟩ := (hbelow jj jj.isLt).choose_spec
    have hle : first jj ≤ (univ : Finset (Fin g)).sup first :=
      le_sup (f := first) (mem_univ jj)
    exact coverage_followers hy hpos hvalue (by change first jj < n; omega) (by omega)
  have hnot : grundy n (n+d) ≠ g := by
    intro h
    exact hmiss ⟨n,n+d,by omega,Or.inl rfl,h⟩
  have hgt : g < grundy n (n+d) := by
    by_contra h
    have hlt : grundy n (n+d) < g := lt_of_le_of_ne (by omega) hnot
    have hm := lower _ hlt
    rw [grundy_mex] at hm
    exact mex_not_mem _ hm
  have hmem : g ∈ followerValues n (n+d) := mem_of_lt_mex
    (show g < mex (followerValues n (n+d)) by rwa [← grundy_mex])
  obtain ⟨⟨x,y⟩, hmove, hg⟩ := mem_followerValues.mp hmem
  rcases hmove with h | h | ⟨k, _, hk, he⟩ | h
  · have hx : x < n := h.1
    have hy : y = n+d := h.2
    subst y
    exact hhigh x (by omega) ((grundy_symmetric _ _).trans hg)
  · have hx : x = n := h.1
    have hy : y < n+d := h.2
    subst x
    have hny : n ≤ y := by
      by_contra! hc
      exact hlow y hc hg
    exact hM n hA₁ y hny (by omega) hg
  · have h₁ : x = n-k := congrArg Prod.fst he
    have h₂ : y = n+d-k := congrArg Prod.snd he
    have h3 : k ≤ n := hk.trans (min_le_left _ _)
    exact hmiss ⟨x,y,by omega,Or.inl (by omega),hg⟩
  · have hsum : x+y = d := by have := h.2; dsimp at this; omega
    by_cases hxy : x ≤ y
    · exact hmiss ⟨x,y,hxy,Or.inr hsum,hg⟩
    · exact hmiss ⟨y,x,by omega,Or.inr (by omega),(grundy_symmetric _ _).trans hg⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro d g
  change CoveredAt d g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_contra h
    obtain ⟨A,hshift⟩ := missed_g_gives_shift h ih
    apply long_partners_obstruct_shift (R := fun x y => grundy x y = g) ?_ ?_ (noLateShortPair g)
      d A hshift
    · intro x y he
      exact (grundy_symmetric _ _).trans he
    · intro x y z h₁ h₂
      exact row_injective x (h₁.trans h₂.symm)
