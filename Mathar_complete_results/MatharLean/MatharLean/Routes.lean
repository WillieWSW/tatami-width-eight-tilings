import MatharLean.Orbits
import MatharLean.Corners

namespace Mathar
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The number of literal four-owner vertices along this interface. -/
def hits (c d : Col) : Nat :=
  (Finset.univ.filter fun y : Fin 7 => FourAt 0 y c d).card

private def route9 : List (List (Phase × Nat)) := [
  [(.inl 1,0)],
  [(.inl 2,0)],
  [(.inl 0,3),(.inr 0,1),(.inl 3,0),(.inr 12,1)],
  [(.inl 4,0)],
  [(.inl 5,0)],
  [(.inl 6,0)],
  [(.inl 7,0)],
  [(.inl 8,0)],
  [(.inl 0,0),(.inr 0,1),(.inl 3,2),(.inr 12,1)]]
private def route24 : List (List (Phase × Nat)) := [
  [(.inr 1,0)],
  [(.inr 2,0),(.inr 5,1)],
  [(.inr 3,0)],
  [(.inr 4,0)],
  [(.inr 2,2),(.inr 5,0)],
  [(.inr 6,0)],
  [(.inr 7,0),(.inr 10,1)],
  [(.inr 8,0)],
  [(.inr 9,0)],
  [(.inr 7,2),(.inr 10,0)],
  [(.inr 11,0)],
  [(.inl 0,1),(.inr 0,2),(.inl 3,1),(.inr 12,0)],
  [(.inr 13,0)],
  [(.inr 14,0),(.inr 17,1)],
  [(.inr 15,0)],
  [(.inr 16,0)],
  [(.inr 14,2),(.inr 17,0)],
  [(.inr 18,0)],
  [(.inr 19,0),(.inr 22,1)],
  [(.inr 20,0)],
  [(.inr 21,0)],
  [(.inr 19,2),(.inr 22,0)],
  [(.inr 23,0)],
  [(.inl 0,1),(.inr 0,0),(.inl 3,1),(.inr 12,2)]]

def routes : Phase → List (Phase × Nat)
  | .inl i => route9[i.val]'i.isLt
  | .inr i => route24[i.val]'i.isLt

abbrev Exit (i : Phase) := Fin (routes i).length
def dest (i : Phase) (e : Exit i) : Phase := ((routes i).get e).1
def fee (i : Phase) (e : Exit i) : Nat := ((routes i).get e).2
private def actualRow (i : Phase) :=
  (columns.filter fun c => decide (MatchesAt 0 (profile i) c)).map fun c => (c,hits (profile i) c)
private def listed (i : Phase) := (routes i).map fun e => (profile e.1,e.2)
private theorem r9_0 : actualRow (.inl 0) = listed (.inl 0) := by decide
private theorem r9_1 : actualRow (.inl 1) = listed (.inl 1) := by decide
private theorem r9_2 : actualRow (.inl 2) = listed (.inl 2) := by decide
private theorem r9_3 : actualRow (.inl 3) = listed (.inl 3) := by decide
private theorem r9_4 : actualRow (.inl 4) = listed (.inl 4) := by decide
private theorem r9_5 : actualRow (.inl 5) = listed (.inl 5) := by decide
private theorem r9_6 : actualRow (.inl 6) = listed (.inl 6) := by decide
private theorem r9_7 : actualRow (.inl 7) = listed (.inl 7) := by decide
private theorem r9_8 : actualRow (.inl 8) = listed (.inl 8) := by decide
private theorem r24_0 : actualRow (.inr 0) = listed (.inr 0) := by decide
private theorem r24_1 : actualRow (.inr 1) = listed (.inr 1) := by decide
private theorem r24_2 : actualRow (.inr 2) = listed (.inr 2) := by decide
private theorem r24_3 : actualRow (.inr 3) = listed (.inr 3) := by decide
private theorem r24_4 : actualRow (.inr 4) = listed (.inr 4) := by decide
private theorem r24_5 : actualRow (.inr 5) = listed (.inr 5) := by decide
private theorem r24_6 : actualRow (.inr 6) = listed (.inr 6) := by decide
private theorem r24_7 : actualRow (.inr 7) = listed (.inr 7) := by decide
private theorem r24_8 : actualRow (.inr 8) = listed (.inr 8) := by decide
private theorem r24_9 : actualRow (.inr 9) = listed (.inr 9) := by decide
private theorem r24_10 : actualRow (.inr 10) = listed (.inr 10) := by decide
private theorem r24_11 : actualRow (.inr 11) = listed (.inr 11) := by decide
private theorem r24_12 : actualRow (.inr 12) = listed (.inr 12) := by decide
private theorem r24_13 : actualRow (.inr 13) = listed (.inr 13) := by decide
private theorem r24_14 : actualRow (.inr 14) = listed (.inr 14) := by decide
private theorem r24_15 : actualRow (.inr 15) = listed (.inr 15) := by decide
private theorem r24_16 : actualRow (.inr 16) = listed (.inr 16) := by decide
private theorem r24_17 : actualRow (.inr 17) = listed (.inr 17) := by decide
private theorem r24_18 : actualRow (.inr 18) = listed (.inr 18) := by decide
private theorem r24_19 : actualRow (.inr 19) = listed (.inr 19) := by decide
private theorem r24_20 : actualRow (.inr 20) = listed (.inr 20) := by decide
private theorem r24_21 : actualRow (.inr 21) = listed (.inr 21) := by decide
private theorem r24_22 : actualRow (.inr 22) = listed (.inr 22) := by decide
private theorem r24_23 : actualRow (.inr 23) = listed (.inr 23) := by decide

private theorem all_rows (i : Phase) : actualRow i=listed i := by
  cases i with
  | inl i =>
    fin_cases i
    · exact r9_0
    · exact r9_1
    · exact r9_2
    · exact r9_3
    · exact r9_4
    · exact r9_5
    · exact r9_6
    · exact r9_7
    · exact r9_8
  | inr i =>
    fin_cases i
    · exact r24_0
    · exact r24_1
    · exact r24_2
    · exact r24_3
    · exact r24_4
    · exact r24_5
    · exact r24_6
    · exact r24_7
    · exact r24_8
    · exact r24_9
    · exact r24_10
    · exact r24_11
    · exact r24_12
    · exact r24_13
    · exact r24_14
    · exact r24_15
    · exact r24_16
    · exact r24_17
    · exact r24_18
    · exact r24_19
    · exact r24_20
    · exact r24_21
    · exact r24_22
    · exact r24_23

theorem exit_exists (i : Phase) {c : Col} (h : height c=8) (m : MatchesAt 0 (profile i) c) :
    ∃ e : Exit i, profile (dest i e)=c := by
  have mem : (c,hits (profile i) c)∈actualRow i := by
    apply List.mem_map.mpr
    exact ⟨c,List.mem_filter.mpr ⟨mem_columns h,decide_eq_true m⟩,rfl⟩
  rw [all_rows] at mem
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
  obtain ⟨e,he⟩ := List.mem_iff_get.mp ha
  refine ⟨e,?_⟩
  unfold dest
  rw [he]
  exact congrArg Prod.fst eq

theorem exit_matches : ∀ i (e : Exit i), MatchesAt 0 (profile i) (profile (dest i e)) := by decide
theorem exit_hits : ∀ i (e : Exit i), hits (profile i) (profile (dest i e))=fee i e := by decide
theorem exit_unique : ∀ i (a b : Exit i), profile (dest i a)=profile (dest i b) → a=b := by decide
end Mathar
