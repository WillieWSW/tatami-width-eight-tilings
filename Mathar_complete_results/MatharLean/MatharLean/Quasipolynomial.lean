import MatharLean.Leading
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

namespace Mathar
open Finset Polynomial
set_option maxRecDepth 4096

/-- Binomial theorem for iterates of the identity plus an additive operator. -/
private theorem binomial_action (D : Op) (f : Values) (q : Nat) (i : Phase) (t : Nat) :
    ((D+1)^q) f i t = ∑ j ∈ range (q+1), q.choose j * ((D^j) f) i t := by
  rw [(Commute.one_right D).add_pow q,AddMonoidHom.finset_sum_apply]
  simp only [Finset.sum_apply,one_pow,mul_one]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Nat.cast_comm (q.choose j) (D^j),op_comp,AddMonoid.End.natCast_apply]
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_id]

theorem newton_vanish (r : Fin 12) {t j : Nat} (h : t<j) : newtonCoeff r t j=0 := by
  unfold newtonCoeff collect
  apply Finset.sum_eq_zero
  intro s _
  exact block_vanish j _ _ _ h

theorem physical_newton (r : Fin 12) (t q : Nat) :
    markedCount (3*(12*q+(r.val+1))) t =
      ∑ j ∈ range (t+1), q.choose j * newtonCoeff r t j := by
  have n : 3*(12*q+(r.val+1))=(36*q+offset r)+1 := by unfold offset; omega
  rw [n,marked_ways]
  calc
    _ = ∑ s : Fin 4, ∑ j ∈ range (q+1), q.choose j * ((defectBlock^j) (ways (offset r))) (seed s) t := by
      apply Finset.sum_congr rfl
      intro s _
      rw [block_iterate,binomial_action]
    _ = ∑ j ∈ range (q+1), q.choose j * newtonCoeff r t j := by
      rw [Finset.sum_comm]
      simp only [newtonCoeff,collect,Finset.mul_sum]
    _ = _ := by
      by_cases h : q≤t
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        have : q<j := by simp only [mem_range] at hj; omega
        simp [Nat.choose_eq_zero_of_lt this]
      · symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        have : t<j := by simp only [mem_range] at hj; omega
        simp [newton_vanish r this]

/-- Explicit rational polynomial in the block index q in its Newton basis. -/
noncomputable def residuePoly (r : Fin 12) (t : Nat) : Polynomial ℚ :=
  ∑ j ∈ range (t+1),
    C ((newtonCoeff r t j : ℚ)/(j.factorial : ℚ)) * descPochhammer ℚ j

theorem residue_eval (r : Fin 12) (t q : Nat) :
    (residuePoly r t).eval (q : ℚ) = (markedCount (3*(12*q+(r.val+1))) t : ℚ) := by
  rw [physical_newton]
  simp only [residuePoly,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
    Nat.cast_sum,Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_choose_eq_descPochhammer_div ℚ]
  ring

theorem residue_degree (r : Fin 12) (t : Nat) : (residuePoly r t).degree = (t : WithBot Nat) := by
  let term (j : Nat) := C ((newtonCoeff r t j : ℚ)/(j.factorial : ℚ)) * descPochhammer ℚ j
  have bound (j : Nat) : (term j).natDegree≤j := by
    exact (Polynomial.natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ j).le
  have nz : (newtonCoeff r t t : ℚ)/(t.factorial : ℚ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (Nat.ne_of_gt (newton_top r t))) (by exact_mod_cast t.factorial_ne_zero)
  have top : (term t).degree=(t : WithBot Nat) := by
    dsimp only [term]
    rw [Polynomial.degree_C_mul nz,Polynomial.degree_eq_natDegree (monic_descPochhammer ℚ t).ne_zero,
      descPochhammer_natDegree]
  have small : (∑ j ∈ range t, term j).degree < (t : WithBot Nat) := by
    cases t with
    | zero => simp
    | succ k =>
      have h := Polynomial.natDegree_sum_le_of_forall_le (range (k+1)) term
        (n:=k) (fun j hj => (bound j).trans (by have := mem_range.mp hj; omega))
      exact (Polynomial.degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  change (∑ j ∈ range (t+1), term j).degree=_
  rw [Finset.sum_range_succ,Polynomial.degree_add_eq_right_of_degree_lt (small.trans_le top.ge),top]

/-- For every fixed meeting count, each positive tileable residue has exactly
the asserted polynomial degree, from q = 0 onwards. -/
theorem fixed_meetings (t r : Nat) (hr : 1≤r) (hr' : r≤12) :
    ∃ p : Polynomial ℚ, p.degree=(t : WithBot Nat) ∧ ∀ q : Nat,
      p.eval (q : ℚ)=(markedCount (3*(12*q+r)) t : ℚ) := by
  let i : Fin 12 := ⟨r-1,by omega⟩
  have e : i.val+1=r := by dsimp [i]; omega
  exact ⟨residuePoly i t,residue_degree i t,fun q => by simpa only [e] using residue_eval i t q⟩
end Mathar
