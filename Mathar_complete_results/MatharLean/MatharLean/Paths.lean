import MatharLean.Routes
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

namespace Mathar

/-- Traces that start in a chosen state and end at a complete boundary.
An edge is a distinct geometric choice, including its orientation. -/
def Path : Nat → Phase → Type
  | 0,i => {_u : Unit // Final (profile i)}
  | k+1,i => (e : Exit i) × Path k (dest i e)

instance pathFintype (k : Nat) (i : Phase) : Fintype (Path k i) := by
  induction k generalizing i with
  | zero => unfold Path; infer_instance
  | succ k ih => unfold Path; letI := ih; infer_instance

def pathCols : (k : Nat) → (i : Phase) → Path k i → Fin (k+1) → Col
  | 0,i,_ => fun _ => profile i
  | k+1,i,p => Fin.cons (profile i) (pathCols k (dest i p.1) p.2)

theorem path_head (k : Nat) (i : Phase) (p : Path k i) : pathCols k i p 0=profile i := by
  cases k <;> simp [pathCols]

structure ValidPath (k : Nat) (i : Phase) (f : Fin (k+1) → Col) : Prop where
  head : f 0=profile i
  full : ∀ j, height (f j)=8
  match_ : ∀ j : Fin k, MatchesAt 0 (f j.castSucc) (f j.succ)
  final : Final (f (Fin.last k))

theorem path_valid (k : Nat) (i : Phase) (p : Path k i) : ValidPath k i (pathCols k i p) := by
  induction k generalizing i with
  | zero => exact ⟨rfl,fun _ => profile_full _,(fun j => Fin.elim0 j),p.property⟩
  | succ k ih =>
    change (e : Exit i) × Path k (dest i e) at p
    obtain ⟨e,t⟩ := p
    have v := ih (dest i e) t
    refine ⟨path_head _ _ _,?_,?_,?_⟩
    · intro j
      refine Fin.cases (profile_full i) (fun z => ?_) j
      simpa only [pathCols,Fin.cons_succ] using v.full z
    · intro j
      refine Fin.cases ?_ (fun z => ?_) j
      · change MatchesAt 0 (profile i) (pathCols k (dest i e) t 0)
        rw [v.head]
        exact exit_matches _ _
      · change MatchesAt 0 (pathCols k (dest i e) t z.castSucc) (pathCols k (dest i e) t z.succ)
        exact v.match_ z
    · exact v.final

theorem path_exists (k : Nat) (i : Phase) (f : Fin (k+1) → Col) (h : ValidPath k i f) :
    ∃ p : Path k i, pathCols k i p=f := by
  induction k generalizing i with
  | zero =>
    let p : Path 0 i := ⟨(),by simpa [←h.head] using h.final⟩
    exact ⟨p,funext (fun j => by have : j=0 := Fin.ext (by have := j.isLt; omega); subst j; exact h.head.symm)⟩
  | succ k ih =>
    have hm := h.match_ 0
    rw [show (0 : Fin (k+1)).castSucc=0 from rfl,h.head] at hm
    let g (j : Fin (k+1)) := f j.succ
    obtain ⟨e,he⟩ := exit_exists i (h.full _) hm
    have tail : ValidPath k (dest i e) g :=
      ⟨he.symm,fun j => h.full j.succ,fun j => h.match_ j.succ,h.final⟩
    obtain ⟨t,ht⟩ := ih _ _ tail
    refine ⟨⟨e,t⟩,funext fun j => Fin.cases h.head.symm (fun z => ?_) j⟩
    exact congrFun ht z

theorem path_injective (k : Nat) (i : Phase) : Function.Injective (pathCols k i) := by
  induction k generalizing i with
  | zero => intro a b _; exact Subtype.ext (Subsingleton.elim _ _)
  | succ k ih =>
    intro a b h
    obtain ⟨e,t⟩ := a; obtain ⟨e',t'⟩ := b
    have tails : pathCols k (dest i e) t = pathCols k (dest i e') t' :=
      funext fun j => congrFun h j.succ
    have heads := congrFun tails 0
    rw [path_head,path_head] at heads
    obtain rfl := exit_unique i e e' heads
    obtain rfl := ih _ tails
    rfl

abbrev SeedPath (k : Nat) := (s : Fin 4) × Path k (seed s)
def pathLayout (k : Nat) (p : SeedPath k) : Layout (k+1) where
  col := pathCols k (seed p.1) p.2
  full := (path_valid _ _ _).full
  left j hj := by
    have h : j=0 := Fin.ext hj
    rw [h,path_head]; exact first_fresh _
  right j hj := by
    have h : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [h]; exact (path_valid _ _ _).final
  join a b hab := by
    let j : Fin k := ⟨a.val,by have := b.isLt; omega⟩
    have ha : j.castSucc=a := Fin.ext rfl
    have hb : j.succ=b := Fin.ext hab
    simpa only [ha,hb] using (path_valid k (seed p.1) p.2).match_ j

theorem pathLayout_bijective (k : Nat) : Function.Bijective (pathLayout k) := by
  constructor
  · rintro ⟨s,t⟩ ⟨s',t'⟩ he
    have h := congrArg Layout.col he
    change pathCols k _ t=pathCols k _ t' at h
    have hh := congrFun h 0
    rw [path_head,path_head] at hh
    obtain rfl := first_unique s s' hh
    obtain rfl := path_injective k _ h
    rfl
  · intro L
    obtain ⟨s,hs⟩ := (first_spec (L.full 0)).mp (L.left 0 rfl)
    have h : ValidPath k (seed s) L.col :=
      ⟨hs.symm,L.full,fun j => L.join j.castSucc j.succ rfl,L.right (Fin.last k) rfl⟩
    obtain ⟨t,ht⟩ := path_exists k (seed s) L.col h
    exact ⟨⟨s,t⟩,Layout.ext_col ht⟩

noncomputable def allPathsEquiv (k : Nat) : SeedPath k ≃ Unmarked (k+1) :=
  (Equiv.ofBijective _ (pathLayout_bijective k)).trans (geometryEquiv _).symm

def pathWeight : (k : Nat) → (i : Phase) → Path k i → Nat
  | 0,_,_ => 0
  | k+1,i,p => fee i p.1 + pathWeight k (dest i p.1) p.2

/-- Cardinality of the set of meeting vertices, grouped by the vertical interface. -/
noncomputable def meetingCount (n : Nat) (S : Set Rect) : Nat := by
  classical
  exact ∑ x : Fin (n-1), (Finset.univ.filter fun y : Fin 7 => Meeting S x y).card

noncomputable def markedCount (n t : Nat) : Nat :=
  Nat.card {S : Unmarked n // meetingCount n S.val=t}

theorem meetingCount_layout (k : Nat) (L : Layout (k+1)) :
    meetingCount (k+1) L.tiles =
      ∑ x : Fin k, hits (L.col x.castSucc) (L.col x.succ) := by
  classical
  unfold meetingCount
  apply Finset.sum_congr rfl
  intro x _
  unfold hits
  congr 1
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (L.meeting_iff x y (by have := x.isLt; omega) y.isLt).trans (four_translate _ _ _ _)

theorem pathWeight_sum (k : Nat) (i : Phase) (p : Path k i) :
    (∑ x : Fin k, hits (pathCols k i p x.castSucc) (pathCols k i p x.succ))=pathWeight k i p := by
  induction k generalizing i with
  | zero => simp [pathWeight]
  | succ k ih =>
    obtain ⟨e,t⟩ := p
    rw [Fin.sum_univ_succ]
    change hits (profile i) (pathCols k (dest i e) t 0) +
      (∑ x : Fin k, hits (pathCols k _ t x.castSucc) (pathCols k _ t x.succ)) =
      fee i e+pathWeight k _ t
    rw [path_head,exit_hits,ih]

theorem meetingCount_path (k : Nat) (p : SeedPath k) :
    meetingCount (k+1) ((allPathsEquiv k p).val) = pathWeight k (seed p.1) p.2 :=
  (meetingCount_layout k (pathLayout k p)).trans (pathWeight_sum _ _ _)

end Mathar
