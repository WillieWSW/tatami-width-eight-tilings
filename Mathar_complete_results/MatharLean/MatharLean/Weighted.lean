import MatharLean.Dynamics
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

namespace Mathar
open Finset Matrix

section
variable {R α β : Type} [CommSemiring R]
def foldWeights (u : R) (l : List (α × Nat)) (f : α → R) : R :=
  (l.map fun p => u^p.2 * f p.1).sum

private theorem sumIndices (l : List α) (f : α → R) :
    (∑ i : Fin l.length, f (l.get i))=(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ e : Fin (l.length+1), f ((a::l).get e))=_
    rw [Fin.sum_univ_succ]; simp [ih]

noncomputable def weighted (u : R) (k : Nat) (i : Phase) : R :=
  ∑ p : Path k i, u^(pathWeight k i p)

theorem weighted_zero (u : R) (i : Phase) : weighted u 0 i = if Final (profile i) then 1 else 0 := by
  classical
  by_cases h : Final (profile i)
  · rw [if_pos h]
    letI : Unique (Path 0 i) := ⟨⟨⟨(),h⟩⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    unfold weighted
    rw [Fintype.sum_unique]
    exact pow_zero u
  · rw [if_neg h]
    letI : IsEmpty (Path 0 i) := ⟨fun p => h p.property⟩
    simp [weighted]

theorem weighted_succ (u : R) (k : Nat) (i : Phase) :
    weighted u (k+1) i=foldWeights u (routes i) (weighted u k) := by
  change (∑ p : (e : Exit i) × Path k (dest i e), u^(fee i p.1+pathWeight k _ p.2))=_
  rw [Fintype.sum_sigma]
  unfold foldWeights
  rw [←sumIndices]
  apply Finset.sum_congr rfl
  intro e _
  simp only [pow_add,weighted,Finset.mul_sum,dest,fee]

theorem weighted_mirror (u : R) (k : Nat) (i : Phase) :
    weighted u k (mirror i)=weighted u k i := by
  induction k generalizing i with
  | zero =>
    have h : ∀ i : Phase, Final (profile (mirror i)) ↔ Final (profile i) := by decide
    simp [weighted_zero,h]
  | succ k ih =>
    have h : ∀ i : Phase, (routes (mirror i)).Perm ((routes i).map fun p => (mirror p.1,p.2)) := by decide
    rw [weighted_succ,weighted_succ,foldWeights,foldWeights,((h i).map _).sum_eq]
    simp [List.map_map,Function.comp_def,ih]

def batch : Nat → Phase → List (Phase × Nat)
  | 0,i => [(i,0)]
  | k+1,i => (routes i).flatMap fun a => (batch k a.1).map fun b => (b.1,a.2+b.2)

private theorem foldShift (u : R) (l : List (α × Nat)) (d : Nat) (f : α → R) :
    foldWeights u (l.map fun p => (p.1,d+p.2)) f = u^d * foldWeights u l f := by
  induction l with
  | nil => simp [foldWeights]
  | cons a l ih =>
    simp only [List.map_cons,foldWeights,List.sum_cons] at ih ⊢
    rw [ih,pow_add,mul_add,mul_assoc]

private theorem foldFlat (u : R) (l : List β) (g : β → List (α × Nat)) (f : α → R) :
    foldWeights u (l.flatMap g) f=(l.map fun a => foldWeights u (g a) f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [foldWeights,List.flatMap_cons] using congrArg (foldWeights u (g a) f + ·) ih

theorem weighted_batch (u : R) (b k : Nat) (i : Phase) :
    weighted u (b+k) i = foldWeights u (batch b i) (weighted u k) := by
  induction b generalizing i with
  | zero => simp [batch,foldWeights]
  | succ b ih =>
    rw [show b+1+k=(b+k)+1 by omega,weighted_succ,batch,foldFlat]
    change ((routes i).map (fun a => u^a.2 * weighted u (b+k) a.1)).sum = _
    congr 1
    apply List.map_congr_left
    intro a _
    rw [ih,foldShift]

def rep : Fin 7 → Phase := ![.inl 2,.inr 8,.inr 2,.inr 11,.inr 5,.inl 8,.inl 5]
def groupOf (p : Phase) : Fin 7 :=
  match p with
  | .inl j => if j=5 then 6 else if j=8 then 5 else 0
  | .inr j => if j.val%12=2 then 2 else if j.val%12=5 then 4 else if j.val%12=8 then 1 else 3

def terms : Fin 7 → List (Fin 7 × Nat) :=
  ![[(0,3),(2,1),(2,1),(4,2),(4,2),(6,0)],[(1,2),(3,0)],[(2,2),(4,0)],
    [(0,1),(2,0),(2,2),(4,1),(4,3),(6,1)],[(1,0),(3,1)],
    [(0,0),(2,1),(2,1),(4,2),(4,2),(6,2)],[(5,0)]]
def startTerms : List (Fin 7 × Nat) := [(0,0),(2,0),(2,0),(4,1),(4,1),(6,0)]
def startBatch : List (Phase × Nat) := (List.ofFn seed).flatMap (batch 2)
def grouped (a : Phase × Nat) : Fin 7 × Nat := (groupOf a.1,a.2)
def hasRep (a : Phase × Nat) : Prop :=
  a.1 = rep (groupOf a.1) ∨ a.1 = mirror (rep (groupOf a.1))
instance (a : Phase × Nat) : Decidable (hasRep a) := by unfold hasRep; infer_instance

private theorem rows3 : ∀ i, ((batch 3 (rep i)).map grouped).Perm (terms i) := by decide
private theorem starts2 : (startBatch.map grouped).Perm startTerms := by decide
private theorem full3 : ∀ i, ∀ a ∈ batch 3 (rep i), hasRep a := by decide
private theorem full2 : ∀ a∈startBatch, hasRep a := by decide

private theorem foldGroup (u : R) (k : Nat) (l : List (Phase × Nat)) (r : List (Fin 7 × Nat))
    (h : ∀ a∈l, hasRep a) (perm : (l.map grouped).Perm r) :
    foldWeights u l (weighted u k)=foldWeights u r (fun j => weighted u k (rep j)) := by
  unfold foldWeights
  rw [←(perm.map _).sum_eq,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  change u^a.2 * weighted u k a.1 = u^a.2 * weighted u k (rep (groupOf a.1))
  congr 1
  rcases h a ha with e|e
  · exact congrArg (weighted u k) e
  · exact (congrArg (weighted u k) e).trans (weighted_mirror u k _)

def paperMatrix (u : R) : Matrix (Fin 7) (Fin 7) R := ![
  ![u^3,0,2*u,0,2*u^2,0,1], ![0,u^2,0,1,0,0,0], ![0,0,u^2,0,1,0,0],
  ![u,0,1+u^2,0,u+u^3,0,u], ![0,1,0,u,0,0,0], ![1,0,2*u,0,2*u^2,0,u^2], ![0,0,0,0,0,1,0]]
def paperStart (u : R) : Fin 7 → R := ![1,0,2,0,2*u,0,1]
def paperEnd : Fin 7 → R := ![1,0,0,1,0,1,0]

set_option maxRecDepth 4000 in
private theorem row_action (u : R) (v : Fin 7 → R) (i : Fin 7) :
    foldWeights u (terms i) v=(paperMatrix u *ᵥ v) i := by
  fin_cases i <;> simp [terms,foldWeights,paperMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem start_action (u : R) (v : Fin 7 → R) :
    foldWeights u startTerms v=dotProduct (paperStart u) v := by
  simp [foldWeights,startTerms,dotProduct,paperStart,Fin.sum_univ_succ]; ring

private theorem three_step (u : R) (k : Nat) (i : Fin 7) :
    weighted u (3+k) (rep i) = (paperMatrix u *ᵥ fun j => weighted u k (rep j)) i := by
  rw [weighted_batch,foldGroup u k _ _ (full3 i) (rows3 i),row_action]

theorem seven_power (u : R) (m : Nat) :
    (fun i => weighted u (3*m) (rep i)) = (paperMatrix u)^m *ᵥ paperEnd := by
  induction m with
  | zero =>
    funext i
    rw [Nat.mul_zero,weighted_zero,pow_zero,Matrix.one_mulVec]
    fin_cases i <;> first | exact if_pos (by decide) | exact if_neg (by decide)
  | succ m ih =>
    funext i
    rw [show 3*(m+1)=3+3*m by omega,three_step,ih,pow_succ',←Matrix.mulVec_mulVec]

noncomputable def boardWeight (u : R) (k : Nat) := ∑ s : Fin 4, weighted u k (seed s)

theorem seven_transfer (u : R) (m : Nat) :
    boardWeight u (3*m+2) = dotProduct (paperStart u) (paperMatrix u ^ m *ᵥ paperEnd) := by
  unfold boardWeight
  have sums : (∑ s : Fin 4, weighted u (3*m+2) (seed s)) =
      ((List.ofFn seed).map (weighted u (3*m+2))).sum := by
    simp [Fin.sum_univ_succ]
  rw [sums,show 3*m+2=2+3*m by omega]
  rw [show weighted u (2+3*m) = (fun p => foldWeights u (batch 2 p) (weighted u (3*m))) from
    funext (weighted_batch u 2 (3*m))]
  rw [←foldFlat]
  change foldWeights u startBatch (weighted u (3*m))=_
  rw [foldGroup u (3*m) startBatch _ full2 starts2,start_action,seven_power]

theorem three_terms (u : R) (k : Nat) (i : Fin 7) :
    weighted u (3+k) (rep i) = foldWeights u (terms i) (fun j => weighted u k (rep j)) := by
  rw [three_step,row_action]

theorem start_terms (u : R) (m : Nat) :
    boardWeight u (3*m+2) = foldWeights u startTerms (fun j => weighted u (3*m) (rep j)) := by
  rw [seven_transfer,start_action,seven_power]

end

theorem weighted_coeff (k : Nat) (i : Phase) (t : Nat) :
    (weighted (Polynomial.X : Polynomial ℚ) k i).coeff t=(ways k i t : ℚ) := by
  classical
  unfold weighted ways
  rw [Polynomial.finset_sum_coeff,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext p
  simp [eq_comm]

theorem boardWeight_coeff (k t : Nat) :
    (boardWeight (Polynomial.X : Polynomial ℚ) k).coeff t=(markedCount (k+1) t : ℚ) := by
  simp only [boardWeight,Polynomial.finset_sum_coeff,weighted_coeff,marked_ways,Nat.cast_sum]

theorem boardWeight_one (k : Nat) : boardWeight (1:ℚ) k = (Nat.card (Unmarked (k+1)) : ℚ) := by
  classical
  rw [Nat.card_congr (allPathsEquiv k).symm,Nat.card_sigma]
  simp [boardWeight,weighted,Nat.card_eq_fintype_card]

end Mathar
