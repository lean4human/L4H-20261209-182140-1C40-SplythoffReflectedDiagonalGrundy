import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.SplitIfs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

def SplythoffReflectedDiagonal.move (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 < p.2) ∨
  (∃ k, 1 ≤ k ∧ k ≤ min p.1 p.2 ∧ q = (p.1 - k, p.2 - k)) ∨
  (1 ≤ min p.1 p.2 ∧ q.1 + q.2 = max p.1 p.2 - min p.1 p.2)

noncomputable def SplythoffReflectedDiagonal.followers (p : ℕ × ℕ) : Finset (ℕ × ℕ) := by
  classical
  let sizes := Finset.range (max p.1 p.2 + 1)
  exact (sizes.product sizes).filter (SplythoffReflectedDiagonal.move p)

private theorem SplythoffReflectedDiagonal.moveDecreases (p q : ℕ × ℕ)
    (h : SplythoffReflectedDiagonal.move p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with h | h | h | h
  · omega
  · omega
  · rcases h with ⟨k, hk, hkm, rfl⟩
    omega
  · omega

private def SplythoffReflectedDiagonal.missingNonempty (s : Finset ℕ) :
    (Finset.range (s.card + 1) \ s).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro h
  have := Finset.card_le_card h
  simp only [Finset.card_range] at this
  omega

def SplythoffReflectedDiagonal.mex (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' (SplythoffReflectedDiagonal.missingNonempty s)

noncomputable def SplythoffReflectedDiagonal.grundy (x y : ℕ) : ℕ := by
  classical
  exact SplythoffReflectedDiagonal.mex (((SplythoffReflectedDiagonal.followers (x, y)).attach.toList.map
    (fun q => SplythoffReflectedDiagonal.grundy q.val.1 q.val.2)).toFinset)
termination_by x + y
decreasing_by
  classical
  exact SplythoffReflectedDiagonal.moveDecreases (x, y) q.val ((Finset.mem_filter.mp q.property).2)

def wishpool_target_prop : Prop :=
  ∀ d g : ℕ, ∃ x y : ℕ,
    x ≤ y ∧ (y = x + d ∨ x + y = d) ∧ SplythoffReflectedDiagonal.grundy x y = g
