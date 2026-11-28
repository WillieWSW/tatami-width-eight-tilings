import MatharLean.Equivalence
namespace Mathar

/-- Literal right/left and top/bottom endpoints in the four quadrants,
with the lattice vertex at (x+1,y+1). -/
def CornerMeeting (S : Set Rect) (x y : Nat) : Prop :=
  ∃ a∈S, ∃ b∈S, ∃ c∈S, ∃ d∈S,
    a.right=x+1 ∧ a.bottom+a.shape.h=y+1 ∧ b.right=x+1 ∧ b.bottom=y+1 ∧
    c.right=x+1+c.shape.w ∧ c.bottom+c.shape.h=y+1 ∧
    d.right=x+1+d.shape.w ∧ d.bottom=y+1 ∧ Distinct4 a b c d

private theorem hor_cut {n x y : Nat} {S : Set Rect} (E : Exact n S) (hx : x+1<n) (hy : y<8)
    {p q : Rect} (mp : p∈S) (mq : q∈S) (hp : p.covers x y) (hq : q.covers (x+1) y)
    (ne : p≠q) : p.right=x+1 ∧ q.right=x+1+q.shape.w := by
  obtain ⟨⟨p₁,p₂⟩,py⟩ := hp
  obtain ⟨⟨q₁,q₂⟩,qy⟩ := hq
  constructor
  · by_contra! h
    exact ne (E.same hx hy mp ⟨⟨by omega,by omega⟩,py⟩ mq ⟨⟨q₁,q₂⟩,qy⟩)
  · by_contra! h
    exact ne (E.same (by omega : x<n) hy mp ⟨⟨p₁,p₂⟩,py⟩ mq ⟨⟨by omega,by omega⟩,qy⟩)

private theorem ver_cut {n x y : Nat} {S : Set Rect} (E : Exact n S) (hx : x<n) (hy : y+1<8)
    {p q : Rect} (mp : p∈S) (mq : q∈S) (hp : p.covers x y) (hq : q.covers x (y+1))
    (ne : p≠q) : p.bottom+p.shape.h=y+1 ∧ q.bottom=y+1 := by
  obtain ⟨px,⟨p₁,p₂⟩⟩ := hp
  obtain ⟨qx,⟨q₁,q₂⟩⟩ := hq
  constructor
  · by_contra! h
    exact ne (E.same hx hy mp ⟨px,⟨by omega,by omega⟩⟩ mq ⟨qx,⟨q₁,q₂⟩⟩)
  · by_contra! h
    exact ne (E.same hx (by omega : y<8) mp ⟨px,⟨p₁,p₂⟩⟩ mq ⟨qx,⟨by omega,by omega⟩⟩)

theorem meeting_iff_four_corners {n : Nat} {S : Set Rect} (E : Exact n S) (x y : Nat)
    (hx : x+1<n) (hy : y<7) : Meeting S x y ↔ CornerMeeting S x y := by
  constructor
  · rintro ⟨a,ma,b,mb,c,mc,d,md,ha,hb,hc,hd,distinct⟩
    have keep := distinct
    obtain ⟨ab,ac,_,_,bd,cd⟩ := keep
    obtain ⟨aR,cR⟩ := hor_cut E hx (by omega) ma mc ha hc ac
    obtain ⟨bR,dR⟩ := hor_cut E hx (by omega) mb md hb hd bd
    obtain ⟨aT,bB⟩ := ver_cut E (by omega) (by omega) ma mb ha hb ab
    obtain ⟨cT,dB⟩ := ver_cut E hx (by omega) mc md hc hd cd
    exact ⟨a,ma,b,mb,c,mc,d,md,aR,aT,bR,bB,cR,cT,dR,dB,distinct⟩
  · rintro ⟨a,ma,b,mb,c,mc,d,md,aR,aT,bR,bB,cR,cT,dR,dB,distinct⟩
    have aw := a.shape.wpos; have ah := a.shape.hpos
    have bw := b.shape.wpos; have bh := b.shape.hpos
    have cw := c.shape.wpos; have ch := c.shape.hpos
    have dw := d.shape.wpos; have dh := d.shape.hpos
    refine ⟨a,ma,b,mb,c,mc,d,md,?_,?_,?_,?_,distinct⟩ <;>
      unfold Rect.covers Rect.cross Rect.spans <;> omega
end Mathar
