import MatharLean.Equivalence
import MatharLean.Orbits

namespace Mathar
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev ChoiceAt (k : Nat) := {s : Fin 4 // Final (profile (advance (seed s) k))}
def orbitLayout (k : Nat) (s : ChoiceAt k) : Layout (k+1) where
  col i := profile (advance (seed s.val) i.val)
  full _ := profile_full _
  left i h := by simpa only [h,advance_zero,firstCol] using first_fresh s.val
  right i h := by
    have hi : i.val=k := by omega
    simpa only [hi] using s.property
  join i j h := by
    rw [←h,advance_succ]
    exact (orbit_edge _).1

theorem orbit_clean (k : Nat) (s : ChoiceAt k) : CleanLayout (orbitLayout k s) := by
  intro i j h
  change CleanAt 0 (profile _) (profile (advance _ j.val))
  rw [←h,advance_succ]
  exact (orbit_edge _).2

theorem forced {k : Nat} (L : Layout (k+1)) (clean : CleanLayout L) (s : Fin 4)
    (h : L.col 0 = firstCol s) (i : Fin (k+1)) :
    L.col i=profile (advance (seed s) i.val) := by
  induction i using Fin.induction with
  | zero => simpa [firstCol] using h
  | succ i ih =>
    have edge : Edge (L.col i.castSucc) (L.col i.succ) :=
      ⟨L.join _ _ rfl,clean _ _ rfl⟩
    rw [ih] at edge
    have e := (next_iff _ (L.full _)).mp edge
    change L.col i.succ = profile (advance (seed s) (i.val+1))
    rw [advance_succ]
    exact e

def fromChoice (k : Nat) (s : ChoiceAt k) : {L : Layout (k+1) // CleanLayout L} :=
  ⟨orbitLayout k s,orbit_clean k s⟩

theorem fromChoice_bijective (k : Nat) : Function.Bijective (fromChoice k) := by
  constructor
  · intro s t h
    have hc := congrArg (fun L : {L : Layout (k+1) // CleanLayout L} => L.val.col 0) h
    change profile (advance (seed s.val) 0)=profile (advance (seed t.val) 0) at hc
    simp only [advance_zero] at hc
    exact Subtype.ext (first_unique _ _ hc)
  · rintro ⟨L,clean⟩
    obtain ⟨s,hs⟩ := (first_spec (L.full 0)).mp (L.left 0 rfl)
    have force := forced L clean s hs.symm
    have last := L.right (Fin.last k) rfl
    rw [force] at last
    let t : ChoiceAt k := ⟨s,last⟩
    refine ⟨t,Subtype.ext ?_⟩
    have hc : (orbitLayout k t).col=L.col := funext fun i => (force i).symm
    change orbitLayout k t=L
    exact Layout.ext_col hc

noncomputable def seedEquiv (k : Nat) : ChoiceAt k ≃ Tatami (k+1) :=
  (Equiv.ofBijective _ (fromChoice_bijective k)).trans (tatamiEquiv _).symm

def positiveCount (n : Nat) : Nat :=
  (if 3 ∣ n then 1 else 0) + (if 9 ∣ n then 1 else 0) + (if 12 ∣ n then 2 else 0)

theorem advance_mod (i : Phase) (k : Nat) : advance i (k%72)=advance i k := by
  cases i with
  | inl i => simp only [advance,Sum.inl.injEq,Fin.mk.injEq]; omega
  | inr i => simp only [advance,Sum.inr.injEq,Fin.mk.injEq]; omega

private theorem terminal_phase_counts : ∀ v : Fin 72,
    Fintype.card (ChoiceAt v.val) = positiveCount (v.val+1) := by decide

theorem positive_count (k : Nat) : tilings (k+1)=positiveCount (k+1) := by
  unfold tilings
  rw [Nat.card_congr (seedEquiv k).symm]
  have ep : ChoiceAt (k%72) = ChoiceAt k := by
    unfold ChoiceAt
    simp only [advance_mod]
  rw [←ep,Nat.card_eq_fintype_card]
  have hf := terminal_phase_counts ⟨k%72,Nat.mod_lt _ (by decide)⟩
  change Fintype.card (ChoiceAt (k%72)) = positiveCount (k%72+1) at hf
  rw [hf]
  unfold positiveCount
  have h3 : (3 ∣ k%72+1) ↔ 3 ∣ k+1 := by omega
  have h9 : (9 ∣ k%72+1) ↔ 9 ∣ k+1 := by omega
  have h12 : (12 ∣ k%72+1) ↔ 12 ∣ k+1 := by omega
  simp only [h3,h9,h12]

def emptyBoard : Tatami 0 :=
  ⟨∅,⟨by simp,by intros; omega⟩,by intros; omega⟩

theorem zero_count : tilings 0=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨emptyBoard,?_⟩
  intro S
  apply Subtype.ext
  change S.val=∅
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  intro p mp
  obtain ⟨a,b,_⟩ := S.property.1.inside p mp
  have := p.shape.wpos
  omega

/-- All board lengths, including the empty board. -/
theorem mathar_count (n : Nat) : tilings n = if n=0 then 1 else positiveCount n := by
  cases n with
  | zero => simpa using zero_count
  | succ k => simpa using positive_count k

/-- The exact formula of the paper with compressed length m. -/
theorem mathar_compressed (m : Nat) (hm : 0<m) :
    tilings (3*m) = 1+(if 3∣m then 1 else 0)+(if 4∣m then 2 else 0) := by
  rw [mathar_count,if_neg (by omega),positiveCount,if_pos (dvd_mul_right _ _)]
  have h9 : 9∣3*m ↔ 3∣m := by omega
  have h12 : 12∣3*m ↔ 4∣m := by omega
  simp only [h9,h12]

theorem period36 (n : Nat) (hn : 0<n) : tilings (n+36)=tilings n := by
  simp only [mathar_count, if_neg (show n+36≠0 by omega),if_neg (show n≠0 by omega),positiveCount]
  have h3 : 3∣n+36 ↔ 3∣n := by omega
  have h9 : 9∣n+36 ↔ 9∣n := by omega
  have h12 : 12∣n+36 ↔ 12∣n := by omega
  simp only [h3,h9,h12]

theorem period_minimal (d : Nat) (hd : ∀ m, 0<m → tilings (3*(m+d))=tilings (3*m)) : 12∣d := by
  have h := hd 12 (by decide)
  rw [mathar_compressed _ (by omega),mathar_compressed _ (by decide)] at h
  split_ifs at h <;> omega
end Mathar
