import MatharLean.Paths
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Mathar
open Finset

abbrev Values := Phase → Nat → Nat
abbrev Op := AddMonoid.End Values

def pay (f : Values) (t : Nat) (a : Phase × Nat) :=
  if a.2 ≤ t then f a.1 (t-a.2) else 0

def terminalValues : Values := fun i t => if t=0 ∧ Final (profile i) then 1 else 0

def transfer : Op where
  toFun f i t := ∑ e : Exit i, pay f t ((routes i).get e)
  map_zero' := by ext i t; simp [pay]
  map_add' f g := by
    ext i t
    change (∑ e : Exit i, pay (f+g) t _) =
      (∑ e : Exit i, pay f t _) + (∑ e : Exit i, pay g t _)
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [pay]; split <;> rfl

def cleanStep : Op where
  toFun f i t := f (advance i 1) t
  map_zero' := rfl
  map_add' _ _ := rfl

def markedStep : Op where
  toFun f i t := ∑ e : Exit i, if 0<fee i e then pay f t ((routes i).get e) else 0
  map_zero' := by ext i t; simp [pay]
  map_add' f g := by
    ext i t
    change (∑ e : Exit i, if 0<fee i e then pay (f+g) t _ else 0) = _+_
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [pay]; split <;> (try split) <;> rfl

theorem free_unique : ∀ i : Phase, ∃! e : Exit i, fee i e=0 := by unfold ExistsUnique; decide
theorem free_dest : ∀ i (e : Exit i), fee i e=0 → dest i e=advance i 1 := by decide

theorem transfer_split : transfer=cleanStep+markedStep := by
  apply AddMonoidHom.ext
  intro f
  funext i t
  obtain ⟨a,ha,hu⟩ := free_unique i
  change (∑ e : Exit i, pay f t ((routes i).get e)) =
    f (advance i 1) t + ∑ e : Exit i, if 0<fee i e then pay f t ((routes i).get e) else 0
  have z : (∑ e : Exit i, if fee i e=0 then pay f t ((routes i).get e) else 0)=f (advance i 1) t := by
    rw [Finset.sum_eq_single a]
    · rw [if_pos ha]
      change (if fee i a≤t then f (dest i a) (t-fee i a) else 0)=_
      simp [ha,free_dest i a ha]
    · intro e _ ne; rw [if_neg (fun he => ne (hu e he))]
    · simp
  rw [←z,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : fee i e=0 <;> simp [he, Nat.pos_of_ne_zero]

noncomputable def ways (k : Nat) (i : Phase) (t : Nat) :=
  Nat.card {p : Path k i // pathWeight k i p=t}

theorem ways_zero : ways 0 = terminalValues := by
  funext i t
  by_cases h : t=0 ∧ Final (profile i)
  · rw [show terminalValues i t=1 from if_pos h]
    obtain ⟨rfl,hf⟩ := h
    apply Nat.card_eq_one_iff_exists.mpr
    exact ⟨⟨⟨(),hf⟩,rfl⟩,fun _ => Subtype.ext (Subtype.ext (Subsingleton.elim _ _))⟩
  · rw [show terminalValues i t=0 from if_neg h]
    letI : IsEmpty {p : Path 0 i // pathWeight 0 i p=t} :=
      ⟨fun p => h ⟨p.property.symm,p.val.property⟩⟩
    exact Nat.card_of_isEmpty

private def splitPath (k : Nat) (i : Phase) (t : Nat) :
    {p : Path (k+1) i // pathWeight (k+1) i p=t} ≃
      ((e : Exit i) × {p : Path k (dest i e) // fee i e+pathWeight k _ p=t}) where
  toFun p := ⟨p.val.1,p.val.2,p.property⟩
  invFun p := ⟨⟨p.1,p.2.val⟩,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ways_succ (k : Nat) : ways (k+1)=transfer (ways k) := by
  classical
  funext i t
  change Nat.card _=∑ e : Exit i, pay (ways k) t ((routes i).get e)
  rw [Nat.card_congr (splitPath k i t),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  change _ = if fee i e≤t then ways k (dest i e) (t-fee i e) else 0
  split
  · rename_i h
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => (show
      fee i e+pathWeight k (dest i e) p=t ↔ pathWeight k (dest i e) p=t-fee i e by omega))
  · rename_i h
    letI : IsEmpty {p : Path k (dest i e) // fee i e+pathWeight k _ p=t} :=
      ⟨fun p => by have := p.property; omega⟩
    exact Nat.card_of_isEmpty

theorem ways_pow (k : Nat) : ways k=(transfer^k) terminalValues := by
  induction k with
  | zero => exact ways_zero
  | succ k ih => rw [ways_succ,ih,pow_succ']; rfl

private noncomputable def markedPathEquiv (k t : Nat) :
    ((s : Fin 4) × {p : Path k (seed s) // pathWeight k (seed s) p=t}) ≃
      {S : Unmarked (k+1) // meetingCount (k+1) S.val=t} :=
  let e : ((s : Fin 4) × {p : Path k (seed s) // pathWeight k (seed s) p=t}) ≃
      {p : SeedPath k // pathWeight k (seed p.1) p.2=t} :=
    ⟨fun p => ⟨⟨p.1,p.2.val⟩,p.2.property⟩,fun p => ⟨p.val.1,p.val.2,p.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  e.trans (Equiv.subtypeEquiv (allPathsEquiv k) (fun p => by rw [meetingCount_path]))

theorem marked_ways (k t : Nat) : markedCount (k+1) t=∑ s : Fin 4, ways k (seed s) t := by
  classical
  unfold markedCount
  rw [Nat.card_congr (markedPathEquiv k t).symm,Nat.card_sigma]
  rfl

/-- The reflection needed after 36 individual column steps. -/
def mirror (i : Phase) := advance i 36
private theorem permMirror : ∀ i : Phase,
    (routes (mirror i)).Perm ((routes i).map (fun p => (mirror p.1,p.2))) := by decide
private theorem final_mirror : ∀ i : Phase, Final (profile (mirror i)) ↔ Final (profile i) := by decide

private theorem sum_get {α : Type} (l : List α) (f : α → Nat) :
    (∑ e : Fin l.length, f (l.get e))=(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ e : Fin (l.length+1), f ((a::l).get e)) = _
    rw [Fin.sum_univ_succ]; simp [ih]

theorem ways_mirror (k : Nat) (i : Phase) (t : Nat) : ways k (mirror i) t=ways k i t := by
  induction k generalizing i t with
  | zero => simp [ways_zero,terminalValues,final_mirror]
  | succ k ih =>
    rw [ways_succ]
    change (∑ e : Fin _, pay (ways k) t ((routes (mirror i)).get e)) =
      (∑ e : Fin _, pay (ways k) t ((routes i).get e))
    rw [sum_get,sum_get,((permMirror i).map (pay (ways k) t)).sum_eq]
    simp [List.map_map, Function.comp_def,pay,ih]
    rfl
end Mathar
