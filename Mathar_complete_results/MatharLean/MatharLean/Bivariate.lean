import MatharLean.Weighted
import MatharLean.Count
import Mathlib.RingTheory.PowerSeries.Inverse
namespace Mathar
open Matrix PowerSeries

def emptyUnmarked : Unmarked 0 := ⟨∅,emptyBoard.property.1⟩
theorem empty_unique (S : Unmarked 0) : S=emptyUnmarked := by
  apply Subtype.ext
  change S.val=∅
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  intro p hp
  obtain ⟨l,r,_⟩ := S.property.inside p hp
  have := p.shape.wpos
  omega

theorem empty_total : Nat.card (Unmarked 0)=1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨emptyUnmarked,empty_unique⟩

theorem empty_marked (t : Nat) : markedCount 0 t=if t=0 then 1 else 0 := by
  have zero (S : Unmarked 0) : meetingCount 0 S.val=0 := by simp [meetingCount]
  by_cases ht : t=0
  · rw [if_pos ht]
    apply Nat.card_eq_one_iff_exists.mpr
    exact ⟨⟨emptyUnmarked,(zero _).trans ht.symm⟩,fun p => Subtype.ext (empty_unique p.val)⟩
  · rw [if_neg ht]
    letI : IsEmpty {S : Unmarked 0 // meetingCount 0 S.val=t} :=
      ⟨fun p => ht (p.property.symm.trans (zero _))⟩
    exact Nat.card_of_isEmpty

abbrev MarkPoly := Polynomial ℚ
abbrev MarkMatrix := Matrix (Fin 7) (Fin 7) MarkPoly

/-- Matrix coefficient of x^k is M^k, over the marking polynomial ring. -/
noncomputable def resolvent (M : MarkMatrix) : PowerSeries MarkMatrix := PowerSeries.mk (M^·)
noncomputable def matrixDen (M : MarkMatrix) : PowerSeries MarkMatrix :=
  1 - X * C MarkMatrix M

theorem left_inverse (M : MarkMatrix) : matrixDen M * resolvent M=1 := by
  rw [matrixDen,sub_mul,one_mul,mul_assoc]
  ext n : 1
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,resolvent]
  | succ n =>
    simp only [map_sub,coeff_succ_X_mul,coeff_C_mul,resolvent,coeff_mk,coeff_one,Nat.succ_ne_zero,if_false]
    rw [←pow_succ',sub_self]

theorem right_inverse (M : MarkMatrix) : resolvent M * matrixDen M=1 := by
  rw [matrixDen,mul_sub,mul_one,←mul_assoc]
  ext n : 1
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,resolvent]
  | succ n =>
    simp only [map_sub,coeff_mul_C,coeff_succ_mul_X,resolvent,coeff_mk,coeff_one,Nat.succ_ne_zero,if_false]
    rw [←pow_succ,sub_self]

noncomputable def denominatorUnit (M : MarkMatrix) : (PowerSeries MarkMatrix)ˣ :=
  ⟨matrixDen M,resolvent M,left_inverse M,right_inverse M⟩

/-- Applies the two boundary vectors to each matrix coefficient. -/
noncomputable def boundarySeries (g : PowerSeries MarkMatrix) : PowerSeries MarkPoly :=
  PowerSeries.mk fun k => dotProduct (paperStart (Polynomial.X : MarkPoly))
    ((PowerSeries.coeff MarkMatrix k g) *ᵥ paperEnd)

noncomputable def markedSeries : PowerSeries MarkPoly :=
  PowerSeries.mk fun m => match m with
   | 0 => 1
   | k+1 => boardWeight (Polynomial.X : MarkPoly) (3*k+2)

theorem markedSeries_coeff (m t : Nat) :
    (PowerSeries.coeff MarkPoly m markedSeries).coeff t=(markedCount (3*m) t : ℚ) := by
  cases m with
  | zero => simp [markedSeries,empty_marked,Polynomial.coeff_one]
  | succ k =>
    simpa only [markedSeries,coeff_mk,show 3*(k+1)=3*k+2+1 by omega] using boardWeight_coeff (3*k+2) t

/-- The bivariate series equals 1+x times the contraction of the actual
two-sided inverse of I-xM. x is the power-series variable and u is polynomial X. -/
theorem bivariate_inverse_formula :
    markedSeries=1+X*boundarySeries (↑(denominatorUnit (paperMatrix (Polynomial.X : MarkPoly)))⁻¹) := by
  ext m : 1
  cases m with
  | zero =>
    simp [markedSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    simp only [markedSeries,coeff_mk,map_add,coeff_one,Nat.succ_ne_zero,if_false,zero_add,coeff_succ_X_mul]
    have invval (M : MarkMatrix) : (↑(denominatorUnit M)⁻¹ : PowerSeries MarkMatrix)=resolvent M := rfl
    rw [invval,boundarySeries,coeff_mk,resolvent,coeff_mk,seven_transfer]
end Mathar
