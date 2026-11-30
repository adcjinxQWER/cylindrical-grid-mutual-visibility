import Lean.Elab.Tactic.Omega
import Std

/-!
A cylinder has rows 0,...,s-1 and cyclic columns 0,...,t-1.
A walk records an actual edge at every step. Its last vertex is exempt
from the obstacle test, exactly as in the definition of mutual visibility.
-/
namespace Cylinder

abbrev Vertex := Nat × Nat

def Inside (s t : Nat) (u : Vertex) : Prop := u.1 < s ∧ u.2 < t

def Edge (t : Nat) (u v : Vertex) : Prop :=
  (u.2 = v.2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
  (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2 ∨
    (u.2 = 0 ∧ v.2 + 1 = t) ∨ (v.2 = 0 ∧ u.2 + 1 = t)))

instance (s t) (u : Vertex) : Decidable (Inside s t u) := by
  unfold Inside
  infer_instance

instance (t) (u v : Vertex) : Decidable (Edge t u v) := by
  unfold Edge
  infer_instance

def gap (a b : Nat) : Nat := a - b + (b - a)

def ring (t a b : Nat) : Nat := min (gap a b) (t - gap a b)

def dist (t : Nat) (a b : Vertex) : Nat := gap a.1 b.1 + ring t a.2 b.2

@[simp] theorem dist_self (t : Nat) (u : Vertex) : dist t u u = 0 := by
  simp [dist, gap, ring]

theorem dist_comm (t : Nat) (u v : Vertex) : dist t u v = dist t v u := by
  simp only [dist, ring, gap]
  rw [Nat.add_comm (u.1 - v.1) _, Nat.add_comm (u.2 - v.2) _]

private theorem ring_step {t x y z : Nat} (hx : x < t) (hy : y < t) (hz : z < t)
    (h : x + 1 = y ∨ y + 1 = x ∨ (x = 0 ∧ y + 1 = t) ∨ (y = 0 ∧ x + 1 = t)) :
    ring t x z ≤ ring t y z + 1 := by
  unfold ring gap
  rcases h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

theorem edge_lower {s t : Nat} {u v z : Vertex}
    (hu : Inside s t u) (hv : Inside s t v) (hz : Inside s t z) (e : Edge t u v) :
    dist t u z ≤ dist t v z + 1 := by
  rcases e with ⟨hc, he⟩ | ⟨hr, he⟩
  · simp only [dist, hc, gap]
    rcases he with he | he <;> omega
  · have h := ring_step hu.2 hv.2 hz.2 he
    simp only [dist, hr]
    omega

inductive Walk (s t : Nat) (free : Vertex → Prop) (finish : Vertex) : Vertex → Nat → Prop
  | done (valid : Inside s t finish) : Walk s t free finish finish 0
  | step {u v n} (valid : Inside s t u) (edge : Edge t u v)
      (clear : n = 0 ∨ free v) (tail : Walk s t free finish v n) :
      Walk s t free finish u (n + 1)

namespace Walk
theorem start_inside {s t F z u n} (w : Walk s t F z u n) : Inside s t u := by
  cases w with
  | done h => exact h
  | step h _ _ _ => exact h

theorem finish_inside {s t F z u n} (w : Walk s t F z u n) : Inside s t z := by
  induction w with
  | done h => exact h
  | step _ _ _ _ ih => exact ih

theorem lower {s t F z u n} (w : Walk s t F z u n) : dist t u z ≤ n := by
  induction w with
  | done h => simp
  | step h e _ tail ih =>
    have h' := edge_lower h tail.start_inside tail.finish_inside e
    omega

theorem weaken {s t} {F G : Vertex → Prop} {z u n} (w : Walk s t F z u n)
    (imp : ∀ v, F v → G v) : Walk s t G z u n := by
  induction w with
  | done h => exact .done h
  | step h e c _ ih => exact .step h e (c.imp_right (imp _)) ih

end Walk

/-- The obstacle-free walk is compared to *all* walks of the actual graph. -/
def Visible (s t : Nat) (marked : Vertex → Prop) (u v : Vertex) : Prop :=
  ∃ n, Walk s t (fun x => ¬ marked x) v u n ∧
    ∀ m, Walk s t (fun _ => True) v u m → n ≤ m

def Mutual (s t : Nat) (M : List Vertex) : Prop :=
  M.Nodup ∧ (∀ u ∈ M, Inside s t u) ∧
    ∀ u ∈ M, ∀ v ∈ M, u ≠ v → Visible s t (fun x => x ∈ M) u v

theorem visible_of_dist_walk {s t M u v}
    (w : Walk s t (fun x => ¬ M x) v u (dist t u v)) : Visible s t M u v :=
  ⟨_, w, fun _ w' => w'.lower⟩

end Cylinder
