import MatharLean.Geometry

namespace Mathar

def alphabet : List Band := [.w1,.w2,.w3,.t1,.t2]
theorem mem_alphabet (b : Band) : b ∈ alphabet := by cases b <;> decide

/-- Exhaust the vertical enumStacks. Fuel bounds the number of tiles, not strip length. -/
def enumStacks : Nat → Nat → List Col
  | 0, h => if h=0 then [[]] else []
  | k+1, h => if h=0 then [[]] else alphabet.flatMap fun b =>
      if b.h ≤ h then (enumStacks k (h-b.h)).map (b::·) else []

theorem twice_length (l : Col) : 2*l.length ≤ height l := by
  induction l with
  | nil => decide
  | cons b l ih =>
    have hb := b.bounds.2.2
    simp only [List.length_cons,height]
    omega

theorem enumStacks_complete {l : Col} (k : Nat) (hk : l.length≤k) : l∈enumStacks k (height l) := by
  induction k generalizing l with
  | zero =>
    have : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l; decide
  | succ k ih =>
    cases l with
    | nil => simp [enumStacks,height]
    | cons b l =>
      have hb := b.bounds.2.2
      have hne : b.h+height l ≠ 0 := by omega
      simp only [enumStacks,height,if_neg hne,List.mem_flatMap]
      refine ⟨b,mem_alphabet b,?_⟩
      rw [if_pos (by omega)]
      apply List.mem_map.mpr
      exact ⟨l,by simpa only [Nat.add_sub_cancel_left] using ih (by simpa using hk),rfl⟩

def columns := enumStacks 4 8
theorem mem_columns {l : Col} (h : height l=8) : l∈columns := by
  have bound := twice_length l
  have hm := enumStacks_complete (l:=l) 4 (by omega)
  simpa only [h,columns] using hm

def Edge (c d : Col) : Prop := MatchesAt 0 c d ∧ CleanAt 0 c d
instance (c d : Col) : Decidable (Edge c d) := by unfold Edge; infer_instance
end Mathar
