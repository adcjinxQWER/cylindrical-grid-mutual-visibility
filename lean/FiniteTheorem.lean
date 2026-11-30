import Threshold
import Small
import ShortCases

namespace Cylinder
open Small

theorem circumference12 (s : Nat) : HasMaximum s 12 (min (3*s) (2*12)) :=
  from_thresholds h8t12_mutual h8t12_mutual (by decide) h8t12_size s

theorem circumference13 (s : Nat) : HasMaximum s 13 (min (3*s) (2*13)) :=
  from_thresholds h8t13_mutual h9t13_mutual (by decide) h9t13_size s

theorem circumference14 (s : Nat) : HasMaximum s 14 (min (3*s) (2*14)) :=
  from_thresholds h9t14_mutual h10t14_mutual (by decide) h10t14_size s

theorem circumference15 (s : Nat) : HasMaximum s 15 (min (3*s) (2*15)) :=
  from_thresholds h10t15_mutual h10t15_mutual (by decide) h10t15_size s

theorem circumference16 (s : Nat) : HasMaximum s 16 (min (3*s) (2*16)) :=
  from_thresholds h10t16_mutual h11t16_mutual (by decide) h11t16_size s

theorem circumference17 (s : Nat) : HasMaximum s 17 (min (3*s) (2*17)) :=
  from_thresholds h11t17_mutual h12t17_mutual (by decide) h12t17_size s

/-- Both optimality and attainment, for every height (including zero). -/
theorem small_circumferences (s t : Nat) (lo : 12 ≤ t) (hi : t ≤ 17) :
    HasMaximum s t (min (3*s) (2*t)) := by
  have cases_t : t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 := by omega
  rcases cases_t with rfl | rfl | rfl | rfl | rfl | rfl
  · exact circumference12 s
  · exact circumference13 s
  · exact circumference14 s
  · exact circumference15 s
  · exact circumference16 s
  · exact circumference17 s

#print axioms small_circumferences
#print axioms upper
#print axioms from_thresholds

end Cylinder
