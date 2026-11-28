import MatharLean.Geometry

namespace Mathar

/-- Arbitrary columns, with the two outside boundaries and every interior
horizontal adjacency checked geometrically. No orbit data enter this type. -/
structure Layout (n : Nat) where
  col : Fin n → Col
  full : ∀ i, height (col i) = 8
  left : ∀ i, i.val = 0 → Fresh (col i)
  right : ∀ i, i.val+1 = n → Final (col i)
  join : ∀ i j, i.val+1 = j.val → MatchesAt 0 (col i) (col j)

namespace Layout
variable {n : Nat}
@[ext] theorem ext_col {L K : Layout n} (e : L.col=K.col) : L=K := by
  cases L; cases K; congr

def row (L : Layout n) (x y : Nat) : Rect :=
  if hx : x<n then atRow x 0 y (L.col ⟨x,hx⟩) else default

theorem row_eq (L : Layout n) {x : Nat} (hx : x<n) (y : Nat) :
    L.row x y = atRow x 0 y (L.col ⟨x,hx⟩) := dif_pos hx

def tiles (L : Layout n) : Set Rect := {p | ∃ x<n, ∃ y<8, L.row x y=p}

theorem row_spec (L : Layout n) {x y : Nat} (hx : x<n) (hy : y<8) :
    let p := L.row x y
    p.covers x y ∧ p.bottom+p.shape.h ≤ 8 ∧ ∀ z, p.spans z → L.row x z=p := by
  have h := atRow_spec x 0 y (L.col ⟨x,hx⟩) (Nat.zero_le _) (by simpa [L.full] using hy)
  simp only [L.full,zero_add] at h
  simpa only [row_eq L hx] using And.intro (And.intro h.1 h.2.1) h.2.2.2

theorem adjacent (L : Layout n) {x y : Nat} (hx : x+1<n) (hy : y<8)
    (h : (L.row x y).cross (x+1) ∨ (L.row (x+1) y).cross x) :
    L.row x y = L.row (x+1) y := by
  have hx₀ : x<n := by omega
  have edge := (matches_translate x _ _).mpr (L.join ⟨x,hx₀⟩ ⟨x+1,hx⟩ rfl)
  simp only [row_eq L hx₀, row_eq L hx] at h ⊢
  exact edge ⟨y,hy⟩ h

private theorem along (L : Layout n) (p : Rect) (a k y : Nat) (h : a+k<n) (hy : y<8)
    (ha : p.cross a) (hb : p.cross (a+k)) : L.row a y=p ↔ L.row (a+k) y=p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : p.cross (a+k) := by unfold Rect.cross at *; omega
    have hj := ih (by omega) hc
    rw [hj]
    change L.row (a+k) y=p ↔ L.row (a+k+1) y=p
    constructor
    · intro e
      have h' := L.adjacent (x:=a+k) (by omega) hy (Or.inl (e ▸ hb))
      exact h'.symm.trans e
    · intro e
      have h' := L.adjacent (x:=a+k) (by omega) hy (Or.inr (e ▸ hc))
      exact h'.trans e

theorem horizontal (L : Layout n) {p : Rect} {a b y : Nat} (ha : a<n) (hb : b<n)
    (hy : y<8) (e : L.row a y=p) (hc : p.cross b) : L.row b y=p := by
  have h₀ := (L.row_spec ha hy).1.1
  rw [e] at h₀
  rcases le_total a b with hab|hba
  · have h := L.along p a (b-a) y (by omega) hy h₀ (by simpa [Nat.add_sub_of_le hab] using hc)
    rw [Nat.add_sub_of_le hab] at h
    exact h.mp e
  · have h := L.along p b (a-b) y (by omega) hy hc (by simpa [Nat.add_sub_of_le hba] using h₀)
    rw [Nat.add_sub_of_le hba] at h
    exact h.mpr e

theorem owner (L : Layout n) {p : Rect} (hp : p∈L.tiles) {x y : Nat}
    (hx : x<n) (h : p.covers x y) : L.row x y=p := by
  obtain ⟨a,ha,z,hz,e⟩ := hp
  have ex := L.horizontal ha hx hz e h.1
  have v := (L.row_spec hx hz).2.2 y
  rw [ex] at v
  exact v h.2

theorem inside_of_mem (L : Layout n) {p : Rect} (hp : p∈L.tiles) : p.inside n := by
  obtain ⟨a,ha,y,hy,e⟩ := hp
  have spec := L.row_spec ha hy
  rw [e] at spec
  have hc := spec.1.1
  rcases hc with ⟨h₁,h₂⟩
  refine ⟨?_,?_,spec.2.1⟩
  · by_contra! h
    have h₀ : 0<n := by omega
    have at₀ := L.horizontal ha h₀ hy e (show p.cross 0 by unfold Rect.cross; omega)
    have left := L.left ⟨0,h₀⟩ rfl ⟨y,hy⟩
    change (atRow 0 0 y _).shape.w ≤ (atRow 0 0 y _).right at left
    rw [←row_eq L h₀,at₀] at left
    omega
  · by_contra! h
    have he : n-1<n := by omega
    have atE := L.horizontal ha he hy e (show p.cross (n-1) by unfold Rect.cross; omega)
    let c := L.col ⟨n-1,he⟩
    have last := L.right ⟨n-1,he⟩ (by simp; omega) ⟨y,hy⟩
    change (atRow 0 0 y c).right ≤ 1 at last
    rw [row_eq L he] at atE
    have tr : atRow (n-1) 0 y c = (atRow 0 0 y c).shift (n-1) := by
      simpa using atRow_shift (n-1) 0 0 y c
    change atRow (n-1) 0 y c = p at atE
    rw [tr] at atE
    have er := congrArg Rect.right atE
    change n-1+(atRow 0 0 y c).right=p.right at er
    omega

theorem exact_tiles (L : Layout n) : Exact n L.tiles := by
  refine ⟨fun _ hp => L.inside_of_mem hp, ?_⟩
  intro x hx y hy
  exact ⟨L.row x y, ⟨⟨x,hx,y,hy,rfl⟩,(L.row_spec hx hy).1⟩,fun _ h => (L.owner h.1 hx h.2).symm⟩

theorem meeting_iff (L : Layout n) (x y : Nat) (hx : x+1<n) (hy : y<7) :
    Meeting L.tiles x y ↔ FourAt x y (L.col ⟨x,by omega⟩) (L.col ⟨x+1,hx⟩) := by
  have hx₀ : x<n := by omega
  have hy₀ : y<8 := by omega
  have hy₁ : y+1<8 := by omega
  unfold FourAt
  simp only [←row_eq L hx₀,←row_eq L hx]
  constructor
  · rintro ⟨a,ma,b,mb,c,mc,d,md,ca,cb,cc,cd,dist⟩
    rwa [L.owner ma hx₀ ca,L.owner mb hx₀ cb,L.owner mc hx cc,L.owner md hx cd]
  · intro dist
    exact ⟨_,⟨x,hx₀,y,hy₀,rfl⟩,_,⟨x,hx₀,y+1,hy₁,rfl⟩,
           _,⟨x+1,hx,y,hy₀,rfl⟩,_,⟨x+1,hx,y+1,hy₁,rfl⟩,
           (L.row_spec hx₀ hy₀).1,(L.row_spec hx₀ hy₁).1,(L.row_spec hx hy₀).1,
           (L.row_spec hx hy₁).1,dist⟩
end Layout
end Mathar
