import Separation

namespace Cylinder

private theorem ordered {L : List Vertex} (f : Vertex → Nat) (hn : L.Nodup)
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    ∃ S : List Vertex, S.Perm L ∧ S.Pairwise (fun a b => f a < f b) := by
  let le := fun (a b : Vertex) => decide (f a ≤ f b)
  let S := L.mergeSort le
  have perm : S.Perm L := List.mergeSort_perm L le
  have weak : S.Pairwise (fun a b => f a ≤ f b) := by
    have h := List.sorted_mergeSort (le := le)
      (by intro a b c; simp only [le, decide_eq_true_eq]; omega)
      (by intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) L
    simpa only [le, decide_eq_true_eq] using h
  have nd : S.Pairwise (fun a b => a ≠ b) := perm.nodup_iff.mpr hn
  refine ⟨S,perm,List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj hij
  have hle := List.pairwise_iff_getElem.mp weak i j hi hj hij
  have hne := List.pairwise_iff_getElem.mp nd i j hi hj hij
  have ne : f S[i] ≠ f S[j] := fun eq =>
    hne (inj _ (perm.mem_iff.mp (List.getElem_mem hi))
      _ (perm.mem_iff.mp (List.getElem_mem hj)) eq)
  omega

theorem row_bound {s t : Nat} {M : List Vertex} (hm : Mutual s t M) (r : Nat) :
    (M.filter (fun p => decide (p.1 = r))).length ≤ 3 := by
  let L := M.filter (fun p => decide (p.1 = r))
  have hL (p : Vertex) (h : p ∈ L) : p ∈ M ∧ p.1 = r := by
    simpa only [L, List.mem_filter, decide_eq_true_eq] using h
  have hn : L.Nodup := List.filter_sublist.nodup hm.1
  obtain ⟨S, perm, strict⟩ := ordered Prod.snd hn (by
    intro a ha b hb eq
    exact Prod.ext ((hL a ha).2.trans (hL b hb).2.symm) eq)
  have len : S.length = L.length := perm.length_eq
  change L.length ≤ 3
  by_cases small : S.length ≤ 3
  · omega
  · have mem (p : Vertex) (h : p ∈ S) : (r,p.2) ∈ M := by
      have hp := hL p (perm.mem_iff.mp h)
      have eq : p = (r,p.2) := Prod.ext hp.2 rfl
      exact (congrArg (fun z => z ∈ M) eq).mp hp.1
    have lt := List.pairwise_iff_getElem.mp strict
    have h0 : 0 < S.length := by omega
    have h1 : 1 < S.length := by omega
    have h2 : 2 < S.length := by omega
    have h3 : 3 < S.length := by omega
    exact False.elim (no_four_row hm (lt 0 1 h0 h1 (by decide)) (lt 1 2 h1 h2 (by decide)) (lt 2 3 h2 h3 (by decide))
      (mem _ (List.getElem_mem h0)) (mem _ (List.getElem_mem h1)) (mem _ (List.getElem_mem h2)) (mem _ (List.getElem_mem h3)))

theorem col_bound {s t : Nat} {M : List Vertex} (hm : Mutual s t M) (c : Nat) :
    (M.filter (fun p => decide (p.2 = c))).length ≤ 2 := by
  let L := M.filter (fun p => decide (p.2 = c))
  have hL (p : Vertex) (h : p ∈ L) : p ∈ M ∧ p.2 = c := by
    simpa only [L, List.mem_filter, decide_eq_true_eq] using h
  have hn : L.Nodup := List.filter_sublist.nodup hm.1
  obtain ⟨S, perm, strict⟩ := ordered Prod.fst hn (by
    intro a ha b hb eq
    exact Prod.ext eq ((hL a ha).2.trans (hL b hb).2.symm))
  have len : S.length = L.length := perm.length_eq
  change L.length ≤ 2
  by_cases small : S.length ≤ 2
  · omega
  · have mem (p : Vertex) (h : p ∈ S) : (p.1,c) ∈ M := by
      have hp := hL p (perm.mem_iff.mp h)
      have eq : p = (p.1,c) := Prod.ext rfl hp.2
      exact (congrArg (fun z => z ∈ M) eq).mp hp.1
    have lt := List.pairwise_iff_getElem.mp strict
    have h0 : 0 < S.length := by omega
    have h1 : 1 < S.length := by omega
    have h2 : 2 < S.length := by omega
    exact False.elim (no_three_col hm (lt 0 1 h0 h1 (by decide)) (lt 1 2 h1 h2 (by decide))
      (mem _ (List.getElem_mem h0)) (mem _ (List.getElem_mem h1)) (mem _ (List.getElem_mem h2)))

private theorem split_length {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun a => !(p a))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : p a <;> simp [List.filter_cons,h] <;> omega

private theorem fiber_sum {α : Type} (f : α → Nat) (cap n : Nat) (L : List α)
    (within : ∀ a ∈ L, f a < n)
    (each : ∀ j, (L.filter (fun a => decide (f a = j))).length ≤ cap) :
    L.length ≤ cap * n := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons a l => exact False.elim (Nat.not_lt_zero _ (within a List.mem_cons_self))
  | succ n ih =>
    let p := fun a => decide (f a = n)
    let rest := L.filter (fun a => !(p a))
    have sum := split_length p L
    have left : (L.filter p).length ≤ cap := each n
    have sub : rest.Sublist L := List.filter_sublist
    have right : rest.length ≤ cap * n := ih rest (by
      intro a ha
      obtain ⟨hal, hne⟩ := List.mem_filter.mp ha
      have hb := within a hal
      have hn : f a ≠ n := by simpa [p] using hne
      omega) (fun j => Nat.le_trans
        ((sub.filter (fun a => decide (f a = j))).length_le) (each j))
    change (L.filter p).length + rest.length = L.length at sum
    rw [Nat.mul_succ]
    omega

/-- The upper half of the paper's main theorem, for arbitrary cylinder sizes. -/
theorem upper {s t : Nat} {M : List Vertex} (hm : Mutual s t M) :
    M.length ≤ min (3*s) (2*t) := by
  have hr := fiber_sum Prod.fst 3 s M (fun u h => (hm.2.1 u h).1) (row_bound hm)
  have hc := fiber_sum Prod.snd 2 t M (fun u h => (hm.2.1 u h).2) (col_bound hm)
  omega

/-- Expresses the maximum exactly, with both attainment and global optimality. -/
def HasMaximum (s t n : Nat) : Prop :=
  (∃ M, Mutual s t M ∧ M.length = n) ∧ ∀ M, Mutual s t M → M.length ≤ n

end Cylinder
