import Threshold
import Criterion

namespace Cylinder.Layout

def board (f : Nat → List Nat) : Nat → List Vertex
  | 0 => []
  | n+1 => (f n).map (fun c => (n,c)) ++ board f n

@[simp] theorem mem_board {f n i c} :
    (i,c) ∈ board f n ↔ i < n ∧ c ∈ f i := by
  induction n with
  | zero => simp [board]
  | succ n ih =>
    simp only [board,List.mem_append,List.mem_map,Prod.mk.injEq,ih]
    constructor
    · rintro (⟨a,ha,hi,hd⟩ | ⟨hi,hc⟩)
      · subst i; subst c; exact ⟨by omega,ha⟩
      · exact ⟨by omega,hc⟩
    · rintro ⟨hi,hc⟩
      by_cases eq : n = i
      · subst i; exact Or.inl ⟨_,hc,rfl,rfl⟩
      · exact Or.inr ⟨by omega,hc⟩

theorem unique_board {f : Nat → List Nat} (n : Nat) (h : ∀ i, i < n → (f i).Nodup) :
    (board f n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have head : ((f n).map (fun c => (n,c))).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      simp only [List.length_map] at hi hj
      have ne := List.pairwise_iff_getElem.mp (h n (by omega)) i j hi hj hij
      simpa using ne
    apply List.pairwise_append.mpr
    refine ⟨head,ih (fun i hi => h i (by omega)),?_⟩
    intro a ha b hb eq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    subst b
    have := mem_board.mp hb
    omega

theorem prefix_board (f : Nat → List Nat) {h n : Nat} (le : h ≤ n) :
    firstRows h (board f n) = board f h := by
  induction n with
  | zero =>
    have eq : h = 0 := by omega
    subst h
    rfl
  | succ n ih =>
    by_cases eq : h = n+1
    · subst h; apply List.filter_eq_self.mpr
      intro u hu; obtain ⟨i,c⟩ := u; exact decide_eq_true (mem_board.mp hu).1
    · have bound : h ≤ n := by omega
      simp only [firstRows,board,List.filter_append] at *
      have empty : (((f n).map (fun c => (n,c))).filter (fun p => decide (p.1 < h))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
        simp; omega
      rw [empty,List.nil_append]
      exact ih bound

/-- A row has three points except possibly one distinguished row of size m. -/
theorem count {f : Nat → List Nat} (n a m : Nat) (hm : m ≤ 3)
    (sizes : ∀ i, i < n → (f i).length = if i = a then m else 3) :
    (board f n).length + (if a < n then 3-m else 0) = 3*n := by
  induction n with
  | zero => simp [board]
  | succ n ih =>
    have prev := ih (fun i hi => sizes i (by omega))
    have now := sizes n (by omega)
    simp only [board,List.length_append,List.length_map]
    split at prev <;> split at now <;> split <;> omega

/-- The label order in the paper, rotated so row 0 has label 4.
    The index is reduced by at most one wrap in each of the following formulas. -/
def rot (k i : Nat) := if i+2 < k then i+2 else i+2-k
def raw (k u : Nat) := if 2*u < k then 2*u else if k%2 = 1 then 2*u-k
    else if 2*u = k then 1 else 2*(k-u)+1
def label (k i : Nat) := raw k (rot k i)

theorem label_bound {k i : Nat} (hk : 6 ≤ k) (hi : i < k) : label k i < k := by
  unfold label rot; split <;> unfold raw <;> split <;> (try split) <;> (try split) <;> omega

private theorem raw_inj {k a b : Nat} (ha : a < k) (hb : b < k)
    (eq : raw k a = raw k b) : a = b := by
  unfold raw at eq
  repeat' split at eq
  all_goals omega

theorem label_inj {k a b : Nat} (hk : 6 ≤ k) (ha : a < k) (hb : b < k)
    (eq : label k a = label k b) : a = b := by
  have small {i : Nat} (hi : i < k) : rot k i < k := by unfold rot; split <;> omega
  have h := raw_inj (small ha) (small hb) eq
  unfold rot at h
  repeat' split at h
  all_goals omega

theorem label_ends {k i : Nat} (hk : 6 ≤ k) (hi : i < k) :
    (i = 0 → label k i = 4) ∧ (i = 1 → label k i ≠ 0) ∧
    (i+1 = k → label k i = 2) ∧ (i+2 = k → label k i = 0) := by
  unfold label rot; split <;> unfold raw <;> split <;> (try split) <;> (try split) <;> omega

/-- Cyclically consecutive positions have labels at least two apart in either direction. -/
theorem label_adj {k a b : Nat} (hk : 6 ≤ k) (ha : a < k) (hb : b < k)
    (adj : a+1=b ∨ (a+1=k ∧ b=0)) :
    2 ≤ gap (label k a) (label k b) ∧ gap (label k a) (label k b)+2 ≤ k := by
  let u := rot k a
  let v := rot k b
  have hu : u < k := by unfold u rot; split <;> omega
  have hv : v < k := by unfold v rot; split <;> omega
  have near : u+1=v ∨ (u+1=k ∧ v=0) := by
    dsimp [u,v,rot]; split <;> split <;> omega
  change 2 ≤ gap (raw k u) (raw k v) ∧ gap (raw k u) (raw k v)+2 ≤ k
  unfold raw
  repeat' split
  all_goals unfold gap <;> omega

end Cylinder.Layout
