import MatharLean.Dynamics

namespace Mathar

set_option maxRecDepth 4096
theorem op_comp (A B : Op) (f : Values) : (A*B) f=A (B f) := rfl

theorem advance_add (i : Phase) (a b : Nat) : advance (advance i a) b=advance i (a+b) := by
  cases i <;> simp [advance,Nat.mod_add_mod,Nat.add_assoc]

theorem clean_power (k : Nat) (f : Values) (i : Phase) (t : Nat) :
    ((cleanStep^k) f) i t=f (advance i k) t := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ((cleanStep^k) (cleanStep f)) i t=_
    rw [ih,advance_succ]
    rfl

/-- The first marked edge partitions the non-clean k-step paths. -/
def extra : Nat → Op
  | 0 => 0
  | k+1 => cleanStep*extra k + markedStep*transfer^k

theorem power_split (k : Nat) : transfer^k=cleanStep^k+extra k := by
  induction k with
  | zero => simp [extra]
  | succ k ih =>
    calc
      transfer^(k+1) = (cleanStep+markedStep)*transfer^k := by rw [←transfer_split,pow_succ']
      _ = cleanStep*transfer^k + markedStep*transfer^k := add_mul _ _ _
      _ = cleanStep*(cleanStep^k+extra k) + markedStep*transfer^k :=
        congrArg (fun a : Op => cleanStep*a+markedStep*transfer^k) ih
      _ = _ := by rw [mul_add,←pow_succ']; simp [extra,add_assoc]

theorem clean_le (k : Nat) (f : Values) (i : Phase) (t : Nat) :
    f (advance i k) t ≤ ((transfer^k) f) i t := by
  rw [power_split k,←clean_power k f i t]
  exact Nat.le_add_right _ _

/-- Vanishing of all coefficients below a specified meeting count. -/
def Below (d : Nat) (f : Values) : Prop := ∀ i t, t<d → f i t=0

theorem transfer_below {d : Nat} {f : Values} (h : Below d f) : Below d (transfer f) := by
  intro i t ht
  change (∑ e : Exit i, pay f t ((routes i).get e))=0
  apply Finset.sum_eq_zero
  intro e _
  unfold pay; split
  · exact h _ _ (by omega)
  · rfl

theorem power_below (k : Nat) {d : Nat} {f : Values} (h : Below d f) : Below d ((transfer^k) f) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [pow_succ']; exact transfer_below ih

theorem marked_below {d : Nat} {f : Values} (h : Below d f) : Below (d+1) (markedStep f) := by
  intro i t ht
  change (∑ e : Exit i, if 0<fee i e then pay f t ((routes i).get e) else 0)=0
  apply Finset.sum_eq_zero
  intro e _
  split
  · change (if fee i e≤t then f (dest i e) (t-fee i e) else 0)=0
    split
    · exact h _ _ (by omega)
    · rfl
  · rfl

theorem extra_below (k : Nat) {d : Nat} {f : Values} (h : Below d f) : Below (d+1) ((extra k) f) := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro i t ht
    change (extra k f) (advance i 1) t + (markedStep ((transfer^k) f)) i t=0
    rw [ih _ _ ht,marked_below (power_below k h) _ _ ht,zero_add]

def defectBlock : Op := extra 36

theorem block_vanish (j : Nat) (f : Values) : Below j ((defectBlock^j) f) := by
  induction j with
  | zero => intro i t ht; omega
  | succ j ih => rw [pow_succ',op_comp]; exact extra_below 36 ih

theorem block_advance (k : Nat) : ways (36+k) = (1 + defectBlock : Op) (ways k) := by
  calc
    ways (36+k) = (transfer^36) (ways k) := by rw [ways_pow (36+k),pow_add,ways_pow k]; rfl
    _ = _ := by
      rw [power_split]
      funext i t
      change ((cleanStep^36) (ways k)) i t + _ = ways k i t + _
      rw [clean_power,show advance i 36=mirror i from rfl,ways_mirror]
      rfl

theorem block_iterate (q k : Nat) : ways (36*q+k) = ((defectBlock+1 : Op)^q) (ways k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 36*(q+1)+k=36+(36*q+k) by omega,block_advance,ih,pow_succ']
    rw [add_comm (1 : Op) defectBlock,op_comp]

private theorem one_edge_le (f : Values) (i : Phase) (e : Exit i) (h : fee i e=1) (t : Nat) :
    f (dest i e) t ≤ (markedStep f) i (t+1) := by
  change _ ≤ ∑ a : Exit i, if 0<fee i a then pay f (t+1) ((routes i).get a) else 0
  apply le_trans _ (Finset.single_le_sum (fun (a : Exit i) _ => Nat.zero_le
    (if 0<fee i a then pay f (t+1) ((routes i).get a) else 0)) (Finset.mem_univ e))
  change _ ≤ if 0<fee i e then (if fee i e≤t+1 then f (dest i e) (t+1-fee i e) else 0) else 0
  simp [h]

private theorem skip_clean (a k : Nat) (f : Values) (i : Phase) (t : Nat) :
    (extra k f) (advance i a) t ≤ (extra (a+k) f) i t := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [show (a+1)+k=(a+k)+1 by omega]
    change _ ≤ (extra (a+k) f) (advance i 1) t + _
    apply le_trans _ (Nat.le_add_right _ _)
    simpa only [advance_add, Nat.add_comm 1 a] using ih (advance i 1)

theorem one_mark_gain (a b : Nat) (i : Phase) (e : Exit (advance i a)) (h : fee _ e=1)
    (f : Values) (t : Nat) :
    f (advance (dest _ e) b) t ≤ (extra (a+(b+1)) f) i (t+1) := by
  calc
    _ ≤ ((transfer^b) f) (dest _ e) t := clean_le _ _ _ _
    _ ≤ (markedStep ((transfer^b) f)) (advance i a) (t+1) := one_edge_le _ _ e h _
    _ ≤ (extra (b+1) f) (advance i a) (t+1) := Nat.le_add_left _ _
    _ ≤ _ := skip_clean a (b+1) f i (t+1)

end Mathar
