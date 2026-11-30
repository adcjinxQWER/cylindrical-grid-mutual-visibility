import FiniteTheorem
import PlainZero
import PlainOne
import JoinedOne
import JoinedTwo
import CappedTwo

namespace Cylinder
open Layout

private theorem residue0 (k s : Nat) (hk : 6 ≤ k) :
    HasMaximum s (3*k+0) (min (3*s) (2*(3*k+0))) := by
  have lowH : 2*(3*k+0)/3 = 2*k := by omega
  have highH : (2*(3*k+0)+2)/3 = 2*k := by omega
  apply from_thresholds (short := board (PlainZero.rows k) (2*k))
    (tall := board (PlainZero.rows k) (2*k))
  · rw [lowH]; exact PlainZero.mutual_layout hk
  · rw [highH]; exact PlainZero.mutual_layout hk
  · intro i
    have hle : i.val ≤ 2*k := by have := i.isLt; omega
    rw [prefix_board _ hle]
    have cnt := count (f := PlainZero.rows k) i.val i.val 3 (by decide) (by
      intro j hj
      have h := PlainZero.sizes (k:=k) (i:=j) (by omega)
      simpa using h)
    simpa using cnt
  · have cnt := count (f := PlainZero.rows k) (2*k) (2*k) 3 (by decide)
      (fun _ hi => PlainZero.sizes hi)
    split at cnt <;> omega

private theorem residue1 (k s : Nat) (hk : 6 ≤ k) :
    HasMaximum s (3*k+1) (min (3*s) (2*(3*k+1))) := by
  have lowH : 2*(3*k+1)/3 = 2*k := by omega
  have highH : (2*(3*k+1)+2)/3 = 2*k+1 := by omega
  apply from_thresholds (short := board (PlainOne.rows k) (2*k))
    (tall := board (JoinedOne.rows k) (2*k+1))
  · rw [lowH]; exact PlainOne.mutual_layout hk
  · rw [highH]; exact JoinedOne.mutual_layout hk
  · intro i
    have hle : i.val ≤ 2*k := by have := i.isLt; omega
    rw [prefix_board _ hle]
    have cnt := count (f := PlainOne.rows k) i.val i.val 3 (by decide) (by
      intro j hj
      have h := PlainOne.sizes (k:=k) (i:=j) (by omega)
      simpa using h)
    simpa using cnt
  · have cnt := count (f := JoinedOne.rows k) (2*k+1) (k) 2 (by decide)
      (fun _ hi => JoinedOne.sizes hi)
    split at cnt <;> omega

private theorem residue2 (k s : Nat) (hk : 6 ≤ k) :
    HasMaximum s (3*k+2) (min (3*s) (2*(3*k+2))) := by
  have lowH : 2*(3*k+2)/3 = 2*k+1 := by omega
  have highH : (2*(3*k+2)+2)/3 = 2*k+2 := by omega
  apply from_thresholds (short := board (JoinedTwo.rows k) (2*k+1))
    (tall := board (CappedTwo.rows k) (2*k+2))
  · rw [lowH]; exact JoinedTwo.mutual_layout hk
  · rw [highH]; exact CappedTwo.mutual_layout hk
  · intro i
    have hle : i.val ≤ 2*k+1 := by have := i.isLt; omega
    rw [prefix_board _ hle]
    have cnt := count (f := JoinedTwo.rows k) i.val i.val 3 (by decide) (by
      intro j hj
      have h := JoinedTwo.sizes (k:=k) (i:=j) (by omega)
      simpa using h)
    simpa using cnt
  · have cnt := count (f := CappedTwo.rows k) (2*k+2) (0) 1 (by decide)
      (fun _ hi => CappedTwo.sizes hi)
    split at cnt <;> omega

/-- The paper's main result, in the attainment-and-optimality formulation. -/
theorem cylinder_maximum (s t : Nat) (ht : 12 ≤ t) : HasMaximum s t (min (3*s) (2*t)) := by
  by_cases small : t ≤ 17
  · exact small_circumferences s t ht small
  · let k := t/3
    have hk : 6 ≤ k := by dsimp [k]; omega
    have cases_t : t = 3*k+0 ∨ t = 3*k+1 ∨ t = 3*k+2 := by dsimp [k]; omega
    rcases cases_t with h | h | h
    · simpa only [← h] using residue0 k s hk
    · simpa only [← h] using residue1 k s hk
    · simpa only [← h] using residue2 k s hk

private theorem greatest_bounded (P : Nat → Prop) (h0 : P 0) (B : Nat)
    (hb : ∀ n, P n → n ≤ B) : ∃ n, P n ∧ ∀ j, P j → j ≤ n := by
  induction B with
  | zero => exact ⟨0,h0,hb⟩
  | succ B ih =>
    by_cases h : P (B+1)
    · exact ⟨_,h,hb⟩
    · apply ih
      intro j hj
      have cap := hb j hj
      have neq : j ≠ B+1 := fun eq => h (eq ▸ hj)
      omega

theorem maximum_exists (s t : Nat) : ∃ n, HasMaximum s t n := by
  let P := fun n => ∃ M, Mutual s t M ∧ M.length = n
  have empty : P 0 := ⟨[],by simp [Mutual],rfl⟩
  obtain ⟨n,w,big⟩ := greatest_bounded P empty (min (3*s) (2*t)) (by
    rintro j ⟨M,hm,rfl⟩
    exact upper hm)
  exact ⟨n,w,fun M hm => big _ ⟨M,hm,rfl⟩⟩

/-- The greatest cardinality of an actual mutually visible set on the cylinder. -/
noncomputable def mutualVisibilityNumber (s t : Nat) : Nat :=
  Classical.choose (maximum_exists s t)

theorem mutualVisibilityNumber_eq (s t : Nat) (ht : 12 ≤ t) :
    mutualVisibilityNumber s t = min (3*s) (2*t) := by
  have a := Classical.choose_spec (maximum_exists s t)
  change HasMaximum s t (mutualVisibilityNumber s t) at a
  have b := cylinder_maximum s t ht
  obtain ⟨M,hm,em⟩ := a.1
  obtain ⟨L,hl,el⟩ := b.1
  have h1 := b.2 M hm
  have h2 := a.2 L hl
  omega

#print axioms mutualVisibilityNumber_eq
#print axioms cylinder_maximum

end Cylinder
