import MatharLean.Blocks

namespace Mathar
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Residue r is stored zero-based: the first positive length is 3*(r+1). -/
def offset (r : Fin 12) := 3*(r.val+1)-1
def aligned : Phase → Bool
  | .inl i => decide (i.val%3=0)
  | .inr i => decide (i.val%3=0)

/-- A witness places one marked transition amongst 36 column transitions.
Both the free prefix and the free suffix are evaluated on exact cycles. -/
def HasOne (i : Phase) (r : Fin 12) : Prop :=
  ∃ a : Fin 36, ∃ e : Exit (advance i a),
    let j := advance (dest _ e) (35-a.val)
    fee _ e=1 ∧ aligned j=true ∧ Final (profile (advance j (offset r)))
instance (i : Phase) (r : Fin 12) : Decidable (HasOne i r) := by
  unfold HasOne; infer_instance

private theorem one_witness : ∀ (i : Phase) (r : Fin 12), aligned i=true → HasOne i r := by decide
private theorem terminating_seed : ∀ r : Fin 12, ∃ s : Fin 4,
    Final (profile (advance (seed s) (offset r))) := by decide

private theorem free_positive (i : Phase) (k : Nat) (hf : Final (profile (advance i k))) :
    0 < ways k i 0 := by
  have positive : 0 < terminalValues (advance i k) 0 := by simp [terminalValues,hf]
  rw [ways_pow]
  exact positive.trans_le (clean_le _ _ _ _)

theorem highest_positive (r : Fin 12) (u : Nat) (i : Phase) (hi : aligned i=true) :
    0 < ((defectBlock^(u+1)) (ways (offset r))) i (u+1) := by
  induction u generalizing i with
  | zero =>
    obtain ⟨a,e,he,hj,hf⟩ := one_witness i r hi
    have h36 : a.val+(35-a.val+1)=36 := by have := a.isLt; omega
    have gain := one_mark_gain a.val (35-a.val) i e he (ways (offset r)) 0
    rw [h36] at gain
    rw [show 0+1=1 by rfl,pow_one]
    exact (free_positive _ _ hf).trans_le gain
  | succ u ih =>
    obtain ⟨a,e,he,hj,_⟩ := one_witness i r hi
    have h36 : a.val+(35-a.val+1)=36 := by have := a.isLt; omega
    have gain := one_mark_gain a.val (35-a.val) i e he
      ((defectBlock^(u+1)) (ways (offset r))) (u+1)
    rw [h36] at gain
    rw [pow_succ' defectBlock (u+1),op_comp]
    exact (ih _ hj).trans_le gain

def collect (f : Values) (t : Nat) := ∑ s : Fin 4, f (seed s) t
noncomputable def newtonCoeff (r : Fin 12) (t j : Nat) :=
  collect ((defectBlock^j) (ways (offset r))) t

theorem newton_top (r : Fin 12) (t : Nat) : 0 < newtonCoeff r t t := by
  unfold newtonCoeff collect
  cases t with
  | zero =>
    obtain ⟨s,hs⟩ := terminating_seed r
    have one := free_positive _ _ hs
    have bound := Finset.single_le_sum (fun (s : Fin 4) _ => Nat.zero_le (ways (offset r) (seed s) 0))
      (Finset.mem_univ s)
    exact one.trans_le bound
  | succ t =>
    have one := highest_positive r t (seed 0) (by decide)
    exact one.trans_le (Finset.single_le_sum (fun (s : Fin 4) _ =>
      Nat.zero_le (((defectBlock^(t+1)) (ways (offset r))) (seed s) (t+1))) (Finset.mem_univ 0))
end Mathar
