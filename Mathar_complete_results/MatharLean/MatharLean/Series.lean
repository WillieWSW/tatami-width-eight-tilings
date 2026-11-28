import MatharLean.Count
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

namespace Mathar
open PowerSeries
open scoped PowerSeries

/-- The exponent records physical board length, just as in Mathar (2013). -/
noncomputable def series : PowerSeries ℚ := PowerSeries.mk fun n => (tilings n : ℚ)
noncomputable def multiples (d : Nat) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem series_split : series = multiples 3 + multiples 9 + 2 • multiples 12 - 3 • (1:PowerSeries ℚ) := by
  ext n
  simp only [series,multiples,map_sub,map_add,map_nsmul,coeff_mk,coeff_one,mathar_count]
  cases n with
  | zero => norm_num
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false,positiveCount,Nat.cast_add]
    split_ifs <;> norm_num

theorem multiples_cancel (d : Nat) (hd : 0<d) :
    multiples d * (1 - (X:PowerSeries ℚ)^d) = 1 := by
  ext n
  simp only [mul_sub,mul_one,map_sub,multiples,coeff_mk,coeff_one,coeff_mul_X_pow']
  by_cases hn : n=0
  · subst n; simp [not_le.mpr hd]
  rw [if_neg hn]
  by_cases hdn : d≤n
  · have eq : n-d+d=n := Nat.sub_add_cancel hdn
    have hiff : d∣n-d ↔ d∣n := by
      conv_rhs => rw [←eq]
      simp
    simp only [if_pos hdn,hiff,sub_self]
  · have hn' : ¬d∣n := fun h => hdn (Nat.le_of_dvd (by omega) h)
    simp [hdn,hn']

noncomputable def numerator : PowerSeries ℚ :=
  let z : PowerSeries ℚ := X
  1+2*z^3+3*z^6+4*z^9+5*z^12+4*z^15+3*z^18
noncomputable def denominator : PowerSeries ℚ :=
  let z : PowerSeries ℚ := X
  1+z^3+z^6-z^12-z^15-z^18

theorem series_times_denominator : series*denominator=numerator := by
  let z : PowerSeries ℚ := X
  let u := 1+z^3+z^6
  let v := u+z^9
  have h3 : denominator=(1-z^3)*(u*v) := by dsimp [denominator,u,v,z]; ring
  have h9 : denominator=(1-z^9)*v := by dsimp [denominator,u,v,z]; ring
  have h12 : denominator=(1-z^12)*u := by dsimp [denominator,u,z]; ring
  have k3 : multiples 3*denominator=u*v := by
    rw [h3,←mul_assoc,multiples_cancel 3 (by decide),one_mul]
  have k9 : multiples 9*denominator=v := by
    rw [h9,←mul_assoc,multiples_cancel 9 (by decide),one_mul]
  have k12 : multiples 12*denominator=u := by
    rw [h12,←mul_assoc,multiples_cancel 12 (by decide),one_mul]
  rw [series_split]
  simp only [sub_mul,add_mul,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc,one_mul,k3,k9,k12]
  dsimp [numerator,denominator,u,v,z]
  ring

/-- Original equation (50), in the formal power series ring over the rationals. -/
theorem mathar_generating_function : series=numerator*denominator⁻¹ := by
  have c : constantCoeff ℚ denominator = 1 := by simp [denominator]
  rw [←series_times_denominator,mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [c]; decide),mul_one]

end Mathar
