import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases

/-! Rectangles are anchored by bottom row and **exclusive** right column.
The main geometric type is an unordered set of literal rectangle placements. -/
namespace Mathar

inductive Shape | wide | tall deriving DecidableEq, Repr, Inhabited
def Shape.w : Shape → Nat | .wide => 3 | .tall => 2
def Shape.h : Shape → Nat | .wide => 2 | .tall => 3
theorem Shape.hpos (s : Shape) : 0 < s.h := by cases s <;> decide
theorem Shape.wpos (s : Shape) : 0 < s.w := by cases s <;> decide

structure Rect where
  right : Nat
  bottom : Nat
  shape : Shape
  deriving DecidableEq, Repr, Inhabited

def Rect.cross (p : Rect) (x : Nat) : Prop := x < p.right ∧ p.right ≤ x + p.shape.w
def Rect.spans (p : Rect) (y : Nat) : Prop := p.bottom ≤ y ∧ y < p.bottom + p.shape.h
def Rect.covers (p : Rect) (x y : Nat) : Prop := p.cross x ∧ p.spans y
def Rect.inside (p : Rect) (n : Nat) : Prop :=
  p.shape.w ≤ p.right ∧ p.right ≤ n ∧ p.bottom + p.shape.h ≤ 8

instance (p : Rect) (x : Nat) : Decidable (p.cross x) := by unfold Rect.cross; infer_instance

/-- Exact cover, counting actual rectangles on the fixed board. -/
structure Exact (n : Nat) (S : Set Rect) : Prop where
  inside : ∀ p ∈ S, p.inside n
  unique : ∀ x < n, ∀ y < 8, ∃! p, p ∈ S ∧ p.covers x y

def Distinct4 (a b c d : Rect) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
instance (a b c d : Rect) : Decidable (Distinct4 a b c d) := by unfold Distinct4; infer_instance

/-- Four different rectangles occupy the four unit squares at the vertex
`(x+1,y+1)`. Rectangularity makes this precisely a meeting of four corners. -/
def Meeting (S : Set Rect) (x y : Nat) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a.covers x y ∧ b.covers x (y+1) ∧ c.covers (x+1) y ∧ d.covers (x+1) (y+1) ∧
    Distinct4 a b c d

def Tatami (n : Nat) := {S : Set Rect // Exact n S ∧ ∀ x, x+1 < n → ∀ y < 7, ¬Meeting S x y}
noncomputable def tilings (n : Nat) : Nat := Nat.card (Tatami n)

inductive Band | w1 | w2 | w3 | t1 | t2 deriving DecidableEq, Repr, Inhabited
def Band.shape : Band → Shape | .w1 | .w2 | .w3 => .wide | .t1 | .t2 => .tall
def Band.rem : Band → Nat | .w1 | .t1 => 1 | .w2 | .t2 => 2 | .w3 => 3
abbrev Band.h (b : Band) := b.shape.h
def Band.tile (b : Band) (x y : Nat) : Rect := ⟨x+b.rem,y,b.shape⟩
theorem Band.bounds (b : Band) : 1 ≤ b.rem ∧ b.rem ≤ b.shape.w ∧ 2 ≤ b.h := by
  cases b <;> decide
theorem Band.tile_cross (b : Band) (x y : Nat) : (b.tile x y).cross x := by
  have hb := b.bounds
  simp only [Band.tile, Rect.cross]
  omega

theorem band_of_cross {p : Rect} {x : Nat} (hp : p.cross x) :
    ∃ b : Band, b.tile x p.bottom = p := by
  obtain ⟨r,y,s⟩ := p
  cases s <;> simp [Rect.cross, Shape.w] at hp
  · rcases (show r=x+1 ∨ r=x+2 ∨ r=x+3 by omega) with h|h|h
    · exact ⟨.w1, by simp [Band.tile,Band.rem,Band.shape,h]⟩
    · exact ⟨.w2, by simp [Band.tile,Band.rem,Band.shape,h]⟩
    · exact ⟨.w3, by simp [Band.tile,Band.rem,Band.shape,h]⟩
  · rcases (show r=x+1 ∨ r=x+2 by omega) with h|h
    · exact ⟨.t1, by simp [Band.tile,Band.rem,Band.shape,h]⟩
    · exact ⟨.t2, by simp [Band.tile,Band.rem,Band.shape,h]⟩

abbrev Col := List Band
def height : Col → Nat | [] => 0 | b::l => b.h + height l

/-- The actual rectangle at a unit cell in a vertically stacked column.
The empty-list value is used only outside the occupied range. -/
def atRow (x lo y : Nat) : Col → Rect
  | [] => ⟨x+1,lo,.wide⟩
  | b::l => if y < lo+b.h then b.tile x lo else atRow x (lo+b.h) y l

theorem atRow_spec (x lo y : Nat) (l : Col) (hy₀ : lo ≤ y) (hy : y < lo+height l) :
    let p := atRow x lo y l
    p.cross x ∧ p.spans y ∧ lo ≤ p.bottom ∧ p.bottom+p.shape.h ≤ lo+height l ∧
      ∀ z, p.spans z → atRow x lo z l = p := by
  induction l generalizing lo with
  | nil => simp [height] at hy; omega
  | cons b l ih =>
    simp only [height] at hy ⊢
    by_cases hb : y < lo+b.h
    · simp only [atRow,if_pos hb]
      refine ⟨b.tile_cross x lo, ⟨hy₀,hb⟩, le_rfl, ?_, ?_⟩
      · change lo+b.h ≤ lo+(b.h+height l); omega
      · intro z hz
        exact if_pos hz.2
    · have s := ih (lo+b.h) (by omega) (by omega)
      simp only [atRow, if_neg hb]
      obtain ⟨sc,ss,sl,sh,sz⟩ := s
      refine ⟨sc,ss,by omega,by omega,?_⟩
      intro z hz
      have hz' := hz.1
      rw [if_neg (by omega)]
      exact sz z hz

def Rect.shift (k : Nat) (p : Rect) : Rect := {p with right := k+p.right}
theorem shift_inj (k : Nat) {p q : Rect} : p.shift k = q.shift k ↔ p=q := by
  cases p; cases q; simp [Rect.shift]
theorem atRow_shift (k x lo y : Nat) (l : Col) :
    atRow (k+x) lo y l = (atRow x lo y l).shift k := by
  induction l generalizing lo with
  | nil => simp [atRow,Rect.shift,Nat.add_assoc]
  | cons b l ih =>
    simp only [atRow]
    split
    · simp [Band.tile,Rect.shift,Nat.add_assoc]
    · exact ih _
theorem cross_shift (k : Nat) (p : Rect) (x : Nat) : (p.shift k).cross (k+x) ↔ p.cross x := by
  simp only [Rect.cross,Rect.shift]; omega

/-- Geometry of two adjacent unit columns; every crossing tile persists. -/
def MatchesAt (x : Nat) (c d : Col) : Prop :=
  ∀ y : Fin 8, let p := atRow x 0 y c; let q := atRow (x+1) 0 y d
               (p.cross (x+1) ∨ q.cross x) → p=q
def FourAt (x y : Nat) (c d : Col) : Prop :=
  Distinct4 (atRow x 0 y c) (atRow x 0 (y+1) c)
    (atRow (x+1) 0 y d) (atRow (x+1) 0 (y+1) d)
def CleanAt (x : Nat) (c d : Col) : Prop := ∀ y : Fin 7, ¬FourAt x y c d
def Fresh (c : Col) : Prop := ∀ y : Fin 8, let p := atRow 0 0 y c; p.shape.w ≤ p.right
def Final (c : Col) : Prop := ∀ y : Fin 8, (atRow 0 0 y c).right ≤ 1
instance (x y : Nat) (c d : Col) : Decidable (FourAt x y c d) := by unfold FourAt; infer_instance
instance (x : Nat) (c d : Col) : Decidable (MatchesAt x c d) := by unfold MatchesAt; infer_instance
instance (x : Nat) (c d : Col) : Decidable (CleanAt x c d) := by unfold CleanAt; infer_instance
instance (c : Col) : Decidable (Fresh c) := by unfold Fresh; infer_instance
instance (c : Col) : Decidable (Final c) := by unfold Final; infer_instance

theorem matches_translate (x : Nat) (c d : Col) : MatchesAt x c d ↔ MatchesAt 0 c d := by
  unfold MatchesAt
  have a (y : Nat) := atRow_shift x 0 0 y c
  have b (y : Nat) := atRow_shift x 1 0 y d
  simp only [Nat.add_zero] at a
  simp only [a,b,shift_inj, Nat.zero_add, cross_shift, show ∀ p : Rect,
    (p.shift x).cross x ↔ p.cross 0 from fun p => by simpa using cross_shift x p 0]

theorem four_translate (x y : Nat) (c d : Col) : FourAt x y c d ↔ FourAt 0 y c d := by
  have a (z : Nat) := atRow_shift x 0 0 z c
  have b (z : Nat) := atRow_shift x 1 0 z d
  simp only [Nat.add_zero] at a
  simp only [FourAt,Distinct4,ne_eq,a,b,shift_inj,Nat.zero_add]
theorem clean_translate (x : Nat) (c d : Col) : CleanAt x c d ↔ CleanAt 0 c d := by
  unfold CleanAt; simp only [four_translate x]

end Mathar
