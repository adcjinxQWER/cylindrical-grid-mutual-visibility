import Cylinder

namespace Cylinder

/-- 0 and 1 are down and up. 2 and 3 are clockwise and counterclockwise. -/
def move (t : Nat) (u : Vertex) : Nat → Vertex
  | 0 => (u.1 + 1, u.2)
  | 1 => (u.1 - 1, u.2)
  | 2 => (u.1, if u.2 + 1 = t then 0 else u.2 + 1)
  | _ => (u.1, if u.2 = 0 then t - 1 else u.2 - 1)

/-- Two bits encode each edge. The kernel checks the side conditions afresh. -/
def routeOK (s t : Nat) (M : List Vertex) (v : Vertex) : Nat → Vertex → Nat → Bool
  | 0, u, _ => decide (u = v ∧ Inside s t v)
  | n + 1, u, code =>
    let w := move t u (code % 4)
    decide (Inside s t u) && (decide (Edge t u w) &&
      (decide (n = 0 ∨ w ∉ M) && routeOK s t M v n w (code / 4)))

theorem route_sound {s t M v n u code} (h : routeOK s t M v n u code = true) :
    Walk s t (fun p => p ∉ M) v u n := by
  induction n generalizing u code with
  | zero =>
    simp only [routeOK, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hb⟩
    exact .done hb
  | succ n ih =>
    simp only [routeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .step h.1 h.2.1 h.2.2.1 (ih h.2.2.2)

/-- One route, in target order, for each selected vertex (including itself). -/
def targetsOK (s t : Nat) (M : List Vertex) (u : Vertex) : List Vertex → List Nat → Bool
  | [], [] => true
  | v :: vs, c :: cs =>
    routeOK s t M v (dist t u v) u c && targetsOK s t M u vs cs
  | _, _ => false

theorem targets_sound {s t M u L codes} (h : targetsOK s t M u L codes = true) :
    ∀ v ∈ L, Visible s t (fun p => p ∈ M) u v := by
  induction L generalizing codes with
  | nil => simp
  | cons v vs ih =>
    cases codes with
    | nil => cases h
    | cons c cs =>
      simp only [targetsOK, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact visible_of_dist_walk (route_sound h.1)
      · exact ih h.2 x hx

def boardOK (s t : Nat) (M : List Vertex) : List Vertex → List (List Nat) → Bool
  | [], [] => true
  | u :: us, cs :: rest =>
    targetsOK s t M u M cs && boardOK s t M us rest
  | _, _ => false

theorem board_sound {s t M sources codes} (h : boardOK s t M sources codes = true) :
    ∀ u ∈ sources, ∀ v ∈ M, Visible s t (fun p => p ∈ M) u v := by
  induction sources generalizing codes with
  | nil => simp
  | cons u us ih =>
    cases codes with
    | nil => cases h
    | cons r rows =>
      simp only [boardOK, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact targets_sound h.1
      · exact ih h.2 x hx

theorem certified {s t M codes} (valid : M.Nodup)
    (inside : ∀ u ∈ M, Inside s t u) (h : boardOK s t M M codes = true) :
    Mutual s t M :=
  ⟨valid, inside, fun u hu v hv _ => board_sound h u hu v hv⟩

end Cylinder
