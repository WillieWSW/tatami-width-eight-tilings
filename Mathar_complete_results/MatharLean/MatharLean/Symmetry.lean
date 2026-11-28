import MatharLean.Count
import Mathlib.Data.Setoid.Basic

namespace Mathar.Symmetry
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Reversing the column axis interchanges the two ends of every brick. -/
def mirrorBand : Band → Band
  | .w1 => .w3 | .w2 => .w2 | .w3 => .w1 | .t1 => .t2 | .t2 => .t1

theorem mirrorBand_geometry (b : Band) :
    (mirrorBand b).shape=b.shape ∧ (mirrorBand b).rem=b.shape.w+1-b.rem := by
  cases b <;> decide

/-- Bottom-to-top stack after reflecting in the column and/or row axes. -/
def mirrorCol (h v : Bool) (c : Col) : Col :=
  let d := if h then c.map mirrorBand else c
  if v then d.reverse else d

def pos (h : Bool) {k : Nat} (i : Fin (k+1)) : Fin (k+1) :=
  if h then ⟨k-i.val,by omega⟩ else i

def congruent {k : Nat} (S T : Tatami (k+1)) : Prop :=
  ∃ h v : Bool, ∀ i : Fin (k+1), ((tatamiEquiv _ T).val.col (pos h i)) =
    mirrorCol h v ((tatamiEquiv _ S).val.col i)

private abbrev atCol (s : Fin 4) (i : Nat) := profile (advance (seed s) i)
private def fam (s : Fin 4) : Bool := decide (s=1 ∨ s=3)
private def endsFamily (c : Col) := decide (c.map Band.h=[2,3,3] ∨ c.map Band.h=[3,3,2])
private theorem endsLeft : ∀ (s : Fin 4) (h v : Bool), endsFamily (mirrorCol h v (atCol s 0))=fam s := by decide
private theorem endsRight : ∀ (s : Fin 4) (r : Fin 72), Final (atCol s r.val) →
    endsFamily (atCol s r.val)=fam s := by decide
private theorem vertical : ∀ s t : Fin 4, fam s=true → fam t=true → s≠t → ∀ i : Fin 72,
    atCol t i.val=mirrorCol false true (atCol s i.val) := by decide
private theorem centralEnd : ∀ s t : Fin 4, fam s=false → fam t=false → s≠t → ∀ i : Fin 72,
    Final (atCol s i.val) → Final (atCol t i.val) → i.val%9=8 := by decide
private theorem central : ∀ s t : Fin 4, fam s=false → fam t=false → s≠t → ∀ i : Fin 9,
    atCol t (8-i.val)=mirrorCol true false (atCol s i.val) := by decide
private theorem mod9 (s : Fin 4) (h : fam s=false) (i : Nat) : atCol s (i%9)=atCol s i := by
  fin_cases s <;> simp [fam,atCol,seed,advance,Nat.add_mod_mod] at h ⊢

private theorem column {k : Nat} (s : ChoiceAt k) (i : Fin (k+1)) :
    ((tatamiEquiv _ (seedEquiv k s)).val.col i)=atCol s.val i.val := by
  simp [seedEquiv,fromChoice,orbitLayout]

private theorem classify {k : Nat} (s t : ChoiceAt k) :
    congruent (seedEquiv k s) (seedEquiv k t) ↔ fam s.val=fam t.val := by
  unfold congruent
  simp only [column]
  let r : Fin 72 := ⟨k%72,by omega⟩
  have reduce (a : Fin 4) (i : Nat) : atCol a (i%72)=atCol a i := congrArg profile (advance_mod _ _)
  have hs : Final (atCol s.val r.val) := by simpa only [r,reduce] using s.property
  have ht : Final (atCol t.val r.val) := by simpa only [r,reduce] using t.property
  constructor
  · rintro ⟨h,v,H⟩
    have e := congrArg endsFamily (H 0)
    change endsFamily (atCol t.val (pos h 0).val)=endsFamily (mirrorCol h v (atCol s.val 0)) at e
    rw [endsLeft] at e
    cases h with
    | false => exact e.symm.trans (endsLeft t.val false false)
    | true =>
      change endsFamily (atCol t.val (k-0))=fam s.val at e
      rw [Nat.sub_zero,←reduce t.val k] at e
      exact e.symm.trans (endsRight _ r ht)
  · intro eqf
    by_cases eq : s.val=t.val
    · exact ⟨false,false,fun _ => by simp [pos,mirrorCol,eq]⟩
    cases hh : fam s.val with
    | true =>
      refine ⟨false,true,fun i => ?_⟩
      change atCol t.val i.val=_
      simpa only [reduce] using vertical _ _ hh (eqf.symm.trans hh) eq ⟨i.val%72,by omega⟩
    | false =>
      have ht' := eqf.symm.trans hh
      have hk := centralEnd _ _ hh ht' eq r hs ht
      change (k%72)%9=8 at hk
      refine ⟨true,false,fun i => ?_⟩
      change atCol t.val (k-i.val)=_
      rw [←mod9 _ ht' (k-i.val),←mod9 _ hh i.val]
      have hx : (k-i.val)%9=8-i.val%9 := by omega
      rw [hx]
      exact central _ _ hh ht' eq ⟨i.val%9,by omega⟩

noncomputable def family {k : Nat} (S : Tatami (k+1)) := fam ((seedEquiv k).symm S).val
noncomputable def boardSetoid (k : Nat) := Setoid.ker (@family k)

theorem equivalent_iff {k : Nat} (S T : Tatami (k+1)) :
    (boardSetoid k).r S T ↔ congruent S T := by
  obtain ⟨s,rfl⟩ := (seedEquiv k).surjective S
  obtain ⟨t,rfl⟩ := (seedEquiv k).surjective T
  change family _=family _ ↔ _
  simp only [family,Equiv.symm_apply_apply,classify]

private abbrev FamilyAt (k : Nat) := {b : Bool // ∃ s : ChoiceAt k, fam s.val=b}
private theorem range_eq (k : Nat) : Set.range (@family k) = {b | ∃ s : ChoiceAt k, fam s.val=b} := by
  ext b
  constructor
  · rintro ⟨S,rfl⟩
    exact ⟨(seedEquiv k).symm S,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨seedEquiv k s,by simp [family]⟩

private theorem smallCard : ∀ r : Fin 72, Fintype.card (FamilyAt r.val) =
    (if 3∣r.val+1 then 1 else 0)+(if 12∣r.val+1 then 1 else 0) := by decide

theorem symmetry_count (k : Nat) : Nat.card (Quotient (boardSetoid k)) =
    (if 3∣k+1 then 1 else 0)+(if 12∣k+1 then 1 else 0) := by
  unfold boardSetoid
  rw [Nat.card_congr (Setoid.quotientKerEquivRange (@family k))]
  rw [range_eq]
  change Nat.card (FamilyAt k)=_
  have ef : FamilyAt (k%72)=FamilyAt k := by
    have ep (s : Fin 4) : Final (atCol s (k%72)) ↔ Final (atCol s k) := by simp only [atCol,advance_mod]
    apply congrArg (fun p : Bool → Prop => Subtype p)
    funext b
    apply propext
    constructor
    · rintro ⟨⟨s,hs⟩,h⟩; exact ⟨⟨s,(ep s).mp hs⟩,h⟩
    · rintro ⟨⟨s,hs⟩,h⟩; exact ⟨⟨s,(ep s).mpr hs⟩,h⟩
  rw [←ef,Nat.card_eq_fintype_card]
  have g := smallCard ⟨k%72,by omega⟩
  change Fintype.card (FamilyAt (k%72))=_ at g
  rw [g]
  simp only [show (3∣k%72+1) ↔ 3∣k+1 by omega,show (12∣k%72+1) ↔ 12∣k+1 by omega]
end Mathar.Symmetry
