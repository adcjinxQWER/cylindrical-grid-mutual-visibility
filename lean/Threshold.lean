import Upper

namespace Cylinder

def firstRows (s : Nat) (M : List Vertex) : List Vertex :=
  M.filter (fun p => decide (p.1 < s))

theorem prefix_mutual {s t} {M : List Vertex} (h : Mutual s t M) (height : Nat) :
    Mutual height t (firstRows height M) := by
  apply mutual_restrict h (fun _ hu => (List.mem_filter.mp hu).1)
    (List.filter_sublist.nodup h.1)
  intro u hu
  exact of_decide_eq_true (List.mem_filter.mp hu).2

theorem extend_mutual {s t} {M : List Vertex} (h : Mutual s t M) {height : Nat}
    (big : s ≤ height) : Mutual height t M := by
  exact mutual_restrict h (fun _ hu => hu) h.1
    (fun u hu => Nat.lt_of_lt_of_le (h.2.1 u hu).1 big)

/-- The two critical heights suffice, uniformly in the circumference. -/
theorem from_thresholds {t : Nat} {short tall : List Vertex}
    (hs : Mutual (2*t/3) t short) (ht : Mutual ((2*t+2)/3) t tall)
    (rows : ∀ i : Fin (2*t/3 + 1), (firstRows i.val short).length = 3*i.val)
    (size : tall.length = 2*t) (s : Nat) : HasMaximum s t (min (3*s) (2*t)) := by
  refine ⟨?_,fun M h => upper h⟩
  by_cases low : s ≤ 2*t/3
  · refine ⟨firstRows s short, prefix_mutual hs s, ?_⟩
    have count := rows ⟨s, by omega⟩
    change (firstRows s short).length = 3*s at count
    omega
  · have ht' : (2*t+2)/3 ≤ s := by omega
    exact ⟨tall, extend_mutual ht ht', by omega⟩

end Cylinder
