import MatharLean.Bivariate
namespace Mathar
open PowerSeries

/-! Independent rational certificates for the unrestricted and one-meeting
series. The zero-meeting channel supplies the forcing for the one-meeting channel. -/
namespace Special
inductive Mode | total | zeroHits | oneHit deriving DecidableEq
abbrev Node := Mode × Fin 7
abbrev PS := PowerSeries ℚ

def observe : Mode → ℚ → Polynomial ℚ → ℚ
  | .total,a,_ => a
  | .zeroHits,_,b => b.coeff 0
  | .oneHit,_,b => b.coeff 1

def targets (m : Mode) (l : List (Fin 7 × Nat)) : List Node :=
  l.flatMap fun (j,c) => match m,c with
    | .total,_ => [(.total,j)]
    | .zeroHits,0 => [(.zeroHits,j)]
    | .oneHit,0 => [(.oneHit,j)]
    | .oneHit,1 => [(.zeroHits,j)]
    | _,_ => []

private theorem observe_fold (m : Mode) (l : List (Fin 7 × Nat)) (f : Fin 7 → ℚ)
    (g : Fin 7 → Polynomial ℚ) :
    observe m (foldWeights 1 l f) (foldWeights Polynomial.X l g) =
      ((targets m l).map (fun a => observe a.1 (f a.2) (g a.2))).sum := by
  induction l with
  | nil => cases m <;> simp [observe,foldWeights,targets]
  | cons a l ih =>
    obtain ⟨j,c⟩ := a
    cases m <;> rcases c with _|_|c <;>
      simp [foldWeights,observe,targets,Polynomial.coeff_X_pow_mul',ih] at ih ⊢ <;>
      exact ih

noncomputable def response (k : Nat) (a : Node) : ℚ :=
  observe a.1 (weighted 1 (3*k) (rep a.2)) (weighted Polynomial.X (3*k) (rep a.2))
def initial {R : Type} [CommSemiring R] (a : Node) : R :=
  if a.1=.oneHit then 0 else paperEnd a.2
def nextNodes (a : Node) := targets a.1 (terms a.2)

private theorem response_zero (a : Node) : response 0 a=initial a := by
  have hw {R : Type} [CommSemiring R] (u : R) (j : Fin 7) :
      weighted u (3*0) (rep j)=paperEnd j := by
    have h := congrFun (seven_power u 0) j
    simpa only [pow_zero,Matrix.one_mulVec] using h
  rcases a with ⟨m,i⟩
  simp only [response,hw]
  cases m <;> fin_cases i <;> simp [observe,initial,paperEnd,Polynomial.coeff_one]

private theorem response_succ (k : Nat) (a : Node) :
    response (k+1) a=((nextNodes a).map (response k)).sum := by
  unfold response
  rw [show 3*(k+1)=3+3*k by omega,three_terms,three_terms,observe_fold]
  rfl

noncomputable def stateSeries (a : Node) : PS := PowerSeries.mk fun k => response k a
def boundary {R : Type} [Semiring R] (m : Mode) : R := if m=.oneHit then 0 else 1
noncomputable def outputSeries (m : Mode) : PS := PowerSeries.mk fun k => match k with
  | 0 => boundary m
  | k+1 => observe m (boardWeight 1 (3*k+2)) (boardWeight Polynomial.X (3*k+2))

private theorem init_C (s : Node) : C ℚ (initial s)=(initial s : PS) := by
  obtain ⟨m,i⟩ := s; cases m <;> fin_cases i <;> simp [initial,paperEnd]

private theorem state_law (s : Node) :
    stateSeries s=initial s+X*((nextNodes s).map stateSeries).sum := by
  rw [←init_C]
  ext n : 1
  cases n with
  | zero => simp [stateSeries,coeff_zero_eq_constantCoeff_apply,response_zero]
  | succ n =>
    simp only [stateSeries,coeff_mk,map_add,coeff_C,Nat.succ_ne_zero,if_false,zero_add,
      coeff_succ_X_mul,map_list_sum,List.map_map,Function.comp_def,response_succ]

private theorem output_law (m : Mode) :
    outputSeries m=boundary m+X*((targets m startTerms).map stateSeries).sum := by
  have b : (boundary m : PS)=C ℚ (boundary m) := by cases m <;> simp [boundary]
  rw [b]
  ext n : 1
  cases n with
  | zero => simp [outputSeries,coeff_zero_eq_constantCoeff_apply,boundary]
  | succ n =>
    simp only [outputSeries,coeff_mk,map_add,coeff_C,Nat.succ_ne_zero,if_false,zero_add,
      coeff_succ_X_mul,map_list_sum,List.map_map,Function.comp_def,stateSeries,coeff_mk]
    rw [start_terms,start_terms,observe_fold]
    rfl

def den {R : Type} [CommRing R] (z : R) : Mode → R
  | .total => 1-3*z+z^3-z^4
  | _ => (1-z^4)^2*(1+z+z^2)

def nums {R : Type} [CommRing R] (z : R) (a : Node) : R :=
  match a.1 with
  | .total => ![(z-1)^2,-z*(z-1),z^2,(z-1)^2,-z*(z-1),(z-1)^2,z*(z-1)^2] a.2
  | .zeroHits =>
    let v := -(z-1)*(z+1)*(z^2+1)*(z^2+z+1)
    let w := -(z-1)*(z+1)^3*(z^2+1)^2
    ![-(z-1)*(z+1)^2*(z^2+1)^3,z*v,z^3*v,v,z^2*v,w,z*w] a.2
  | .oneHit =>
    let v := 2*z^5+5*z^4+6*z^3+6*z^2+2*z+1
    let w := 2*z^7+4*z^6+5*z^5+5*z^4+2*z^3+2*z^2+z+1
    ![2*z^4*(z+1)*(z^2+1)^2,z^2*v,z^2*w,z*v,z*w,2*z^4*(z+1)^2*(z^2+1),
      2*z^5*(z+1)^2*(z^2+1)] a.2

set_option maxHeartbeats 6000000 in
private theorem nums_law {R : Type} [CommRing R] (z : R) (s : Node) :
    nums z s=initial s*den z s.1 + z*((nextNodes s).map (nums z)).sum := by
  obtain ⟨m,i⟩ := s
  cases m <;> fin_cases i <;> simp [nums,initial,paperEnd,den,nextNodes,terms,targets] <;> ring

private theorem den_target {R : Type} [CommRing R] (z : R) (m : Mode) (l : List (Fin 7 × Nat))
    (s : Node) (h : s∈targets m l) : den z s.1=den z m := by
  obtain ⟨⟨j,c⟩,_,h⟩ := List.mem_flatMap.mp h
  cases m <;> rcases c with _|_|c <;> simp_all [den] 

private theorem scale_list {R : Type} [CommRing R] (z : R) (m : Mode) (l : List (Fin 7 × Nat))
    (v : Node → R) : ((targets m l).map v).sum*den z m =
      ((targets m l).map (fun s => v s*den z s.1)).sum := by
  have mulmap (xs : List Node) : (xs.map v).sum*den z m=(xs.map (fun s => v s*den z m)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [add_mul,ih]
  rw [mulmap]
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [den_target z m l s hs]

private theorem unique_system (g f force : Node → PS)
    (hg : ∀ s, g s=force s+X*((nextNodes s).map g).sum)
    (hf : ∀ s, f s=force s+X*((nextNodes s).map f).sum) : g=f := by
  have co (n : Nat) : ∀ s, coeff ℚ n (g s)=coeff ℚ n (f s) := by
    induction n with
    | zero => intro s; rw [hg s,hf s]; simp [coeff_zero_eq_constantCoeff_apply]
    | succ n ih =>
      intro s
      rw [hg s,hf s]
      simp only [map_add,coeff_succ_X_mul,map_list_sum,List.map_map,Function.comp_def,ih]
  funext s
  exact PowerSeries.ext (fun n => co n s)

private theorem scaled (s : Node) : stateSeries s*den X s.1=nums X s := by
  have h := unique_system (fun s => stateSeries s*den X s.1) (nums X)
    (fun s => initial s*den X s.1) (fun a => by
      dsimp only
      rw [state_law a,nextNodes,add_mul,mul_assoc,scale_list X a.1 (terms a.2) stateSeries]
      ) (nums_law X)
  exact congrFun h s

private theorem scaled_output (m : Mode) : outputSeries m*den X m=
    boundary m*den X m + X*((targets m startTerms).map (nums X)).sum := by
  rw [output_law,add_mul,mul_assoc,scale_list]
  simp_rw [scaled]

noncomputable def allSeries : PS := PowerSeries.mk fun m => (Nat.card (Unmarked (3*m)) : ℚ)
noncomputable def oneSeries : PS := PowerSeries.mk fun m => (markedCount (3*m) 1 : ℚ)
private theorem output_total : outputSeries .total=allSeries := by
  ext n : 1
  cases n with
  | zero => simp [outputSeries,allSeries,boundary,empty_total]
  | succ k => simp only [outputSeries,allSeries,coeff_mk,observe,boardWeight_one,show 3*(k+1)=3*k+2+1 by omega]
private theorem output_one : outputSeries .oneHit=oneSeries := by
  ext n : 1
  cases n with
  | zero => simp [outputSeries,oneSeries,boundary,empty_marked]
  | succ k => simp only [outputSeries,oneSeries,coeff_mk,observe,boardWeight_coeff,show 3*(k+1)=3*k+2+1 by omega]

private theorem divide (F P D : PS) (h : F*D=P) (hd : constantCoeff ℚ D=1) : F=P*D⁻¹ := by
  rw [←h,mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [hd]; decide),mul_one]

theorem unrestricted_series : allSeries = (1-X)^2*(1-3*X+X^3-X^4)⁻¹ := by
  apply divide
  · rw [←output_total,←show den (X:PS) .total=1-3*X+X^3-X^4 by rfl,scaled_output]
    simp [boundary,den,targets,startTerms,nums]; ring
  · simp

theorem one_meeting_series : oneSeries =
    (4*X^3*(1+X+2*X^2+2*X^3+4*X^4+4*X^5+3*X^6+2*X^7)) *
      ((1-X^4)^2*(1+X+X^2))⁻¹ := by
  apply divide
  · rw [←output_one,←show den (X:PS) .oneHit=(1-X^4)^2*(1+X+X^2) by rfl,scaled_output]
    simp [boundary,den,targets,startTerms,nums]; ring
  · simp
end Special
end Mathar
