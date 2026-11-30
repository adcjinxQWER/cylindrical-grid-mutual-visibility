import Main

namespace Cylinder.Audit

-- A point may cross the glued cyclic seam. A diagonal jump is forbidden.
example : Edge 12 (0,0) (0,11) := by decide
example : ¬ Edge 12 (0,0) (1,11) := by decide
example : ¬ Inside 1 12 (1,0) := by decide

-- An occupied destination is allowed. An occupied internal vertex is forbidden.
example : routeOK 1 12 [(0,0),(0,11)] (0,11) 1 (0,0) 3 = true := by decide
example : routeOK 1 12 [(0,0),(0,1),(0,2)] (0,2) 2 (0,0) 10 = false := by decide

example : ¬ Mutual 1 12 [(0,0),(0,1),(0,2),(0,3)] := by
  intro h
  exact no_four_row h (a:=0) (b:=1) (c:=2) (d:=3) (r:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example : ¬ Mutual 3 12 [(0,5),(1,5),(2,5)] := by
  intro h
  exact no_three_col h (a:=0) (b:=1) (d:=2) (c:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- The first eligible circumference, both sides of a transition, the
-- paper's figure, and a circumference well beyond the Python test sweep.
example : mutualVisibilityNumber 1 12 = 3 := mutualVisibilityNumber_eq 1 12 (by decide)
example : mutualVisibilityNumber 11 17 = 33 := mutualVisibilityNumber_eq 11 17 (by decide)
example : mutualVisibilityNumber 12 17 = 34 := mutualVisibilityNumber_eq 12 17 (by decide)
example : mutualVisibilityNumber 14 20 = 40 := mutualVisibilityNumber_eq 14 20 (by decide)
example : mutualVisibilityNumber 2000 3001 = 6000 := mutualVisibilityNumber_eq 2000 3001 (by decide)

-- These are the stronger numerical inequalities actually printed in the
-- manuscript's seam calculation (the main proof only needs distance two).
open Cylinder.Layout

theorem seam_table_one {k : Nat} (hk : 6 ≤ k) :
    (∀ a ∈ Band.a1.cols k 2, ∀ m ∈ mid1 k, 3 ≤ ring (3*k+1) a m) ∧
    (∀ m ∈ mid1 k, ∀ b ∈ Band.b1.cols k 4, min 4 (k-4) ≤ ring (3*k+1) m b) := by
  constructor <;> intro u hu v hv <;>
    simp [Band.cols,mid1] at hu hv <;> unfold ring gap <;> omega

theorem seam_table_two {k : Nat} (hk : 6 ≤ k) :
    (∀ a ∈ Band.a2.cols k 2, ∀ m ∈ mid2 k, 3 ≤ ring (3*k+2) a m) ∧
    (∀ m ∈ mid2 k, ∀ b ∈ Band.b2.cols k 4, min 4 (k-4) ≤ ring (3*k+2) m b) ∧
    (∀ e ∈ cap2 k, ∀ a ∈ Band.a2.cols k 4, min 5 (k-4) ≤ ring (3*k+2) e a) := by
  refine ⟨?_,?_,?_⟩ <;> intro u hu v hv <;>
    simp [Band.cols,mid2,cap2] at hu hv <;> unfold ring gap <;> omega

#print axioms Cylinder.mutualVisibilityNumber_eq
end Cylinder.Audit
