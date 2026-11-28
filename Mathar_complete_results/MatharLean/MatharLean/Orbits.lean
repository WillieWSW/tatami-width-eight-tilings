import MatharLean.Columns
import Mathlib.Tactic.FinCases

/-! Candidate cycles. Every outgoing edge is checked against *all* vertical
stacks by ordinary kernel reduction. No evaluated table is an assumption. -/
namespace Mathar
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev Phase := Fin 9 ⊕ Fin 24

private def cycle9 : List Col := [
  [.w3,.w3,.w3,.w3],
  [.w2,.w2,.w2,.w2],
  [.w1,.w1,.w1,.w1],
  [.t2,.w3,.t2],
  [.t1,.w2,.t1],
  [.t2,.w1,.t2],
  [.t1,.w3,.t1],
  [.t2,.w2,.t2],
  [.t1,.w1,.t1]]

private def cycle24 : List Col := [
  [.w3,.t2,.t2],
  [.w2,.t1,.t1],
  [.w1,.w3,.w3,.w3],
  [.w3,.w2,.w2,.w2],
  [.w2,.w1,.w1,.w1],
  [.w1,.t2,.t2],
  [.w3,.t1,.t1],
  [.w2,.w3,.w3,.w3],
  [.w1,.w2,.w2,.w2],
  [.w3,.w1,.w1,.w1],
  [.w2,.t2,.t2],
  [.w1,.t1,.t1],
  [.t2,.t2,.w3],
  [.t1,.t1,.w2],
  [.w3,.w3,.w3,.w1],
  [.w2,.w2,.w2,.w3],
  [.w1,.w1,.w1,.w2],
  [.t2,.t2,.w1],
  [.t1,.t1,.w3],
  [.w3,.w3,.w3,.w2],
  [.w2,.w2,.w2,.w1],
  [.w1,.w1,.w1,.w3],
  [.t2,.t2,.w2],
  [.t1,.t1,.w1]]

def profile : Phase → Col
  | .inl i => cycle9[i.val]'i.isLt
  | .inr i => cycle24[i.val]'i.isLt

def advance : Phase → Nat → Phase
  | .inl i,k => .inl ⟨(i.val+k)%9, Nat.mod_lt _ (by decide)⟩
  | .inr i,k => .inr ⟨(i.val+k)%24, Nat.mod_lt _ (by decide)⟩

@[simp] theorem advance_zero (i : Phase) : advance i 0=i := by
  cases i with
  | inl i => simp [advance,Nat.mod_eq_of_lt i.isLt]
  | inr i => simp [advance,Nat.mod_eq_of_lt i.isLt]

theorem advance_succ (i : Phase) (k : Nat) : advance i (k+1)=advance (advance i k) 1 := by
  cases i <;> simp [advance,Nat.mod_add_mod,Nat.add_assoc]

def seed (s : Fin 4) : Phase :=
  if s=0 then .inl 0 else if s=1 then .inr 0 else if s=2 then .inl 3 else .inr 12

def firstCol (s : Fin 4) := profile (seed s)

private theorem startList : (columns.filter (fun c => decide (Fresh c))) = List.ofFn firstCol := by
  decide

theorem first_spec {c : Col} (hc : height c=8) : Fresh c ↔ ∃ s, firstCol s=c := by
  rw [←List.mem_ofFn,←startList, List.mem_filter]
  simp [mem_columns hc]

theorem first_fresh : ∀ s : Fin 4, Fresh (firstCol s) := by decide
theorem first_unique : ∀ s t : Fin 4, firstCol s=firstCol t → s=t := by decide
theorem profile_full : ∀ i : Phase, height (profile i)=8 := by decide

private def candidates (i : Phase) := columns.filter fun d => decide (Edge (profile i) d)

private theorem row_9_0 : candidates (.inl 0) = [profile (advance (.inl 0) 1)] := by decide
private theorem row_9_1 : candidates (.inl 1) = [profile (advance (.inl 1) 1)] := by decide
private theorem row_9_2 : candidates (.inl 2) = [profile (advance (.inl 2) 1)] := by decide
private theorem row_9_3 : candidates (.inl 3) = [profile (advance (.inl 3) 1)] := by decide
private theorem row_9_4 : candidates (.inl 4) = [profile (advance (.inl 4) 1)] := by decide
private theorem row_9_5 : candidates (.inl 5) = [profile (advance (.inl 5) 1)] := by decide
private theorem row_9_6 : candidates (.inl 6) = [profile (advance (.inl 6) 1)] := by decide
private theorem row_9_7 : candidates (.inl 7) = [profile (advance (.inl 7) 1)] := by decide
private theorem row_9_8 : candidates (.inl 8) = [profile (advance (.inl 8) 1)] := by decide
private theorem row_24_0 : candidates (.inr 0) = [profile (advance (.inr 0) 1)] := by decide
private theorem row_24_1 : candidates (.inr 1) = [profile (advance (.inr 1) 1)] := by decide
private theorem row_24_2 : candidates (.inr 2) = [profile (advance (.inr 2) 1)] := by decide
private theorem row_24_3 : candidates (.inr 3) = [profile (advance (.inr 3) 1)] := by decide
private theorem row_24_4 : candidates (.inr 4) = [profile (advance (.inr 4) 1)] := by decide
private theorem row_24_5 : candidates (.inr 5) = [profile (advance (.inr 5) 1)] := by decide
private theorem row_24_6 : candidates (.inr 6) = [profile (advance (.inr 6) 1)] := by decide
private theorem row_24_7 : candidates (.inr 7) = [profile (advance (.inr 7) 1)] := by decide
private theorem row_24_8 : candidates (.inr 8) = [profile (advance (.inr 8) 1)] := by decide
private theorem row_24_9 : candidates (.inr 9) = [profile (advance (.inr 9) 1)] := by decide
private theorem row_24_10 : candidates (.inr 10) = [profile (advance (.inr 10) 1)] := by decide
private theorem row_24_11 : candidates (.inr 11) = [profile (advance (.inr 11) 1)] := by decide
private theorem row_24_12 : candidates (.inr 12) = [profile (advance (.inr 12) 1)] := by decide
private theorem row_24_13 : candidates (.inr 13) = [profile (advance (.inr 13) 1)] := by decide
private theorem row_24_14 : candidates (.inr 14) = [profile (advance (.inr 14) 1)] := by decide
private theorem row_24_15 : candidates (.inr 15) = [profile (advance (.inr 15) 1)] := by decide
private theorem row_24_16 : candidates (.inr 16) = [profile (advance (.inr 16) 1)] := by decide
private theorem row_24_17 : candidates (.inr 17) = [profile (advance (.inr 17) 1)] := by decide
private theorem row_24_18 : candidates (.inr 18) = [profile (advance (.inr 18) 1)] := by decide
private theorem row_24_19 : candidates (.inr 19) = [profile (advance (.inr 19) 1)] := by decide
private theorem row_24_20 : candidates (.inr 20) = [profile (advance (.inr 20) 1)] := by decide
private theorem row_24_21 : candidates (.inr 21) = [profile (advance (.inr 21) 1)] := by decide
private theorem row_24_22 : candidates (.inr 22) = [profile (advance (.inr 22) 1)] := by decide
private theorem row_24_23 : candidates (.inr 23) = [profile (advance (.inr 23) 1)] := by decide

private theorem allRows (i : Phase) : candidates i = [profile (advance i 1)] := by
  cases i with
  | inl i =>
    fin_cases i
    · exact row_9_0
    · exact row_9_1
    · exact row_9_2
    · exact row_9_3
    · exact row_9_4
    · exact row_9_5
    · exact row_9_6
    · exact row_9_7
    · exact row_9_8
  | inr i =>
    fin_cases i
    · exact row_24_0
    · exact row_24_1
    · exact row_24_2
    · exact row_24_3
    · exact row_24_4
    · exact row_24_5
    · exact row_24_6
    · exact row_24_7
    · exact row_24_8
    · exact row_24_9
    · exact row_24_10
    · exact row_24_11
    · exact row_24_12
    · exact row_24_13
    · exact row_24_14
    · exact row_24_15
    · exact row_24_16
    · exact row_24_17
    · exact row_24_18
    · exact row_24_19
    · exact row_24_20
    · exact row_24_21
    · exact row_24_22
    · exact row_24_23

theorem next_iff (i : Phase) {d : Col} (hd : height d=8) :
    Edge (profile i) d ↔ d=profile (advance i 1) := by
  have h := congrArg (d ∈ ·) (allRows i)
  simpa [candidates,List.mem_filter,mem_columns hd] using (Iff.of_eq h)

theorem orbit_edge (i : Phase) : Edge (profile i) (profile (advance i 1)) :=
  (next_iff i (profile_full _)).mpr rfl
end Mathar
