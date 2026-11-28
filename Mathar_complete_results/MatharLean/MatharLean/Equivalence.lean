import MatharLean.Layout

namespace Mathar

theorem Exact.same {n : Nat} {S : Set Rect} (E : Exact n S) {p q : Rect} {x y : Nat}
    (hx : x<n) (hy : y<8) (mp : p∈S) (cp : p.covers x y) (mq : q∈S) (cq : q.covers x y) :
    p=q :=
  (E.unique x hx y hy).unique ⟨mp,cp⟩ ⟨mq,cq⟩

/-- Induct up a single column of an arbitrary exact cover. At the cut `lo`
there is no tile straddling that horizontal level in this column. -/
private theorem coverAbove {n : Nat} {S : Set Rect} (E : Exact n S) (x : Nat) (hx : x<n)
    (lo : Nat) (hlo : lo≤8)
    (barrier : ∀ p ∈ S, p.cross x → p.bottom<lo → p.bottom+p.shape.h≤lo) :
    ∃ l : Col, lo+height l=8 ∧
      ∀ y, lo≤y → y<8 → atRow x lo y l ∈ S ∧ (atRow x lo y l).covers x y := by
  by_cases endcut : lo=8
  · exact ⟨[],by simpa [height] using endcut,by intros; omega⟩
  · have hlt : lo<8 := by omega
    obtain ⟨p,⟨mp,hc,hloP,hiP⟩,_⟩ := E.unique x hx lo hlt
    have bot : p.bottom=lo := by
      by_contra! hn
      have := barrier p mp hc (by omega)
      omega
    obtain ⟨b,hb⟩ := band_of_cross hc
    rw [bot] at hb
    have hh : b.h=p.shape.h := congrArg (fun t : Rect => t.shape.h) hb
    have hi : lo+b.h ≤ 8 := by
      have := (E.inside p mp).2.2; omega
    have bp := b.bounds.2.2
    have bar' : ∀ q ∈ S, q.cross x → q.bottom < lo+b.h → q.bottom+q.shape.h ≤ lo+b.h := by
      intro q mq cq below
      by_contra! above
      let z := lo+b.h-1
      have hz : z<8 := by dsimp [z]; omega
      have ep : p.spans z := by unfold Rect.spans; dsimp [z]; omega
      have eq' : q.spans z := by unfold Rect.spans; dsimp [z]; omega
      have hqp := E.same hx hz mq ⟨cq,eq'⟩ mp ⟨hc,ep⟩
      subst q; omega
    obtain ⟨l,hl,hs⟩ := coverAbove E x hx (lo+b.h) hi bar'
    refine ⟨b::l,by simp only [height]; omega,?_⟩
    intro y yl yh
    by_cases htop : y<lo+b.h
    · simp only [atRow,if_pos htop,hb]
      exact ⟨mp,hc,by unfold Rect.spans; omega⟩
    · simp only [atRow,if_neg htop]
      exact hs y (by omega) yh
termination_by 8-lo
decreasing_by have := b.bounds.2.2; omega

theorem column_of_exact {n : Nat} {S : Set Rect} (E : Exact n S) (x : Fin n) :
    ∃ l : Col, height l=8 ∧ ∀ y<8, atRow x 0 y l ∈ S ∧ (atRow x 0 y l).covers x y := by
  simpa using (coverAbove E x x.isLt 0 (by decide) (by intros; omega))

private theorem band_inj {x lo : Nat} {b d : Band} (h : b.tile x lo=d.tile x lo) : b=d := by
  cases b <;> cases d <;> simp_all [Band.tile,Band.shape,Band.rem]

/-- Equal geometric cell labels determine the ordered stack, including phases. -/
theorem stack_inj (x lo : Nat) (c d : Col) (ht : height c=height d)
    (same : ∀ y, lo≤y → y<lo+height c → atRow x lo y c=atRow x lo y d) : c=d := by
  induction c generalizing lo d with
  | nil =>
    cases d with
    | nil => rfl
    | cons b l => have := b.bounds.2.2; simp only [height] at ht; omega
  | cons b l ih =>
    cases d with
    | nil => have := b.bounds.2.2; simp only [height] at ht; omega
    | cons k t =>
      have hb := b.bounds.2.2
      have hk := k.bounds.2.2
      simp only [height] at ht same
      have h := same lo le_rfl (by omega)
      simp only [atRow, if_pos (show lo<lo+b.h by omega), if_pos (show lo<lo+k.h by omega)] at h
      obtain rfl := band_inj h
      congr 1
      refine ih (lo+b.h) t (by omega) ?_
      intro y yl yh
      have z := same y (by omega) (by omega)
      simpa only [atRow,if_neg (show ¬ y<lo+b.h by omega)] using z

noncomputable def layoutOf {n : Nat} {S : Set Rect} (E : Exact n S) : Layout n := by
  classical
  let f (i : Fin n) := (column_of_exact E i).choose
  have spec (i : Fin n) := (column_of_exact E i).choose_spec
  refine ⟨f,fun i => (spec i).1,?_,?_,?_⟩
  · intro i hi y
    obtain ⟨hm,_⟩ := (spec i).2 y y.isLt
    have h := (E.inside _ hm).1
    change (atRow i.val 0 y (f i)).shape.w ≤ (atRow i.val 0 y (f i)).right at h
    simpa only [hi] using h
  · intro i hi y
    obtain ⟨hm,_⟩ := (spec i).2 y y.isLt
    have hr := (E.inside _ hm).2.1
    change (atRow i.val 0 y (f i)).right ≤ n at hr
    have h := atRow_shift i.val 0 0 y (f i)
    simp only [Nat.add_zero] at h
    rw [h] at hr
    change i.val+(atRow 0 0 y (f i)).right ≤ n at hr
    change (atRow 0 0 y (f i)).right ≤ 1
    omega
  · intro i j hij
    apply (matches_translate i.val _ _).mp
    intro y
    dsimp only
    intro hcross
    obtain ⟨mp,cp⟩ := (spec i).2 y y.isLt
    obtain ⟨mq,cq⟩ := (spec j).2 y y.isLt
    rw [hij] at hcross ⊢
    rcases hcross with a|b
    · exact E.same j.isLt y.isLt mp ⟨a,cp.2⟩ mq cq
    · exact E.same i.isLt y.isLt mp cp mq ⟨b,cq.2⟩

theorem layoutOf_spec {n : Nat} {S : Set Rect} (E : Exact n S) {x y : Nat} (hx : x<n) (hy : y<8) :
    (layoutOf E).row x y ∈ S ∧ ((layoutOf E).row x y).covers x y := by
  rw [Layout.row_eq _ hx]
  exact (column_of_exact E ⟨x,hx⟩).choose_spec.2 y hy

theorem layoutOf_tiles {n : Nat} {S : Set Rect} (E : Exact n S) : (layoutOf E).tiles=S := by
  ext p
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact (layoutOf_spec E hx hy).1
  · intro mp
    obtain ⟨first,last,top⟩ := E.inside p mp
    have w := p.shape.wpos
    have h := p.shape.hpos
    have hx : p.right-1<n := by omega
    have hy : p.bottom<8 := by omega
    have cp : p.covers (p.right-1) p.bottom := by unfold Rect.covers Rect.cross Rect.spans; omega
    have s := layoutOf_spec E hx hy
    exact ⟨_,hx,_,hy,E.same hx hy s.1 s.2 mp cp⟩

theorem Layout.tiles_inj {n : Nat} {L K : Layout n} (h : L.tiles=K.tiles) : L=K := by
  have eq_col : L.col=K.col := by
    funext i
    apply stack_inj i.val 0 (L.col i) (K.col i) ((L.full i).trans (K.full i).symm)
    intro y _ hy
    rw [L.full,zero_add] at hy
    have mem : L.row i y∈K.tiles := h ▸ (show L.row i y∈L.tiles from ⟨i,i.isLt,y,hy,rfl⟩)
    have e := K.owner mem i.isLt (L.row_spec i.isLt hy).1
    simpa only [Layout.row_eq _ i.isLt] using e.symm
  cases L; cases K; congr

def Unmarked (n : Nat) := {S : Set Rect // Exact n S}
noncomputable def geometryEquiv (n : Nat) : Unmarked n ≃ Layout n where
  toFun S := layoutOf S.2
  invFun L := ⟨L.tiles,L.exact_tiles⟩
  left_inv S := Subtype.ext (layoutOf_tiles S.2)
  right_inv L := Layout.tiles_inj (layoutOf_tiles L.exact_tiles)

def CleanLayout {n : Nat} (L : Layout n) : Prop :=
  ∀ i j : Fin n, i.val+1=j.val → CleanAt 0 (L.col i) (L.col j)

theorem clean_iff {n : Nat} (L : Layout n) :
    CleanLayout L ↔ ∀ x, x+1<n → ∀ y<7, ¬Meeting L.tiles x y := by
  constructor
  · intro h x hx y hy m
    have edge := h ⟨x,by omega⟩ ⟨x+1,hx⟩ rfl
    exact (clean_translate x _ _).mpr edge ⟨y,hy⟩ ((L.meeting_iff x y hx hy).mp m)
  · intro h i j ij
    apply (clean_translate i.val _ _).mp
    intro y four
    have hx : i.val+1<n := ij ▸ j.isLt
    have he : (⟨i.val+1,hx⟩ : Fin n)=j := Fin.ext ij
    apply h i.val hx y.val y.isLt
    apply (L.meeting_iff i.val y.val hx y.isLt).mpr
    simpa only [he] using four

noncomputable def tatamiEquiv (n : Nat) : Tatami n ≃ {L : Layout n // CleanLayout L} where
  toFun S := ⟨layoutOf S.2.1,(clean_iff _).mpr (by rw [layoutOf_tiles]; exact S.2.2)⟩
  invFun L := ⟨L.val.tiles,L.val.exact_tiles,(clean_iff _).mp L.property⟩
  left_inv S := Subtype.ext (layoutOf_tiles S.2.1)
  right_inv L := Subtype.ext (Layout.tiles_inj (layoutOf_tiles L.val.exact_tiles))
end Mathar
