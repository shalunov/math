import PrintedLocalSelectionMeasureGame821

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.LocalSelection
noncomputable section

def enumRawWord (n : ℕ) : Word := (Encodable.decode (α:=Word) n).getD []

theorem enumRawWord_surj : Surjective enumRawWord := fun w=>⟨Encodable.encode w,by simp [enumRawWord]⟩

def insideOpenCodes (U : Set Tape) (n : ℕ) : ClopenCode := by
  classical
  exact ((Finset.range n).image enumRawWord).filter (fun w=>rawCylinder w⊆U)

theorem insideOpenCodes_mono (U : Set Tape) : Monotone (insideOpenCodes U) := by
  classical
  intro i j h p hp
  rcases Finset.mem_filter.mp hp with ⟨q,hq⟩
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp q
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr
    ((Finset.mem_range.mp hk).trans_le h),rfl⟩,hq⟩

theorem insideOpenCodes_subset (U : Set Tape) (n : ℕ) : (insideOpenCodes U n).carrier⊆U := by
  classical
  intro x hx
  obtain ⟨p,hp,m⟩ := ClopenCode.carrier_mem.mp hx
  exact (Finset.mem_filter.mp hp).2 m

theorem insideOpenCodes_cover (U : Set Tape) (ou : IsOpen U) :
    (⋃ n,(insideOpenCodes U n).carrier)=U := by
  classical
  apply Subset.antisymm (iUnion_subset fun n=>insideOpenCodes_subset U n)
  intro r hr
  obtain ⟨n,_,hn⟩ := InvariantsUniversality.JPCube.exists_prefix ou hr 0
  obtain ⟨k,hk⟩ := enumRawWord_surj (tapePrefix r n)
  have hq : rawCylinder (enumRawWord k)⊆U := by rwa [hk,rawCylinder_at']
  exact mem_iUnion.mpr ⟨k+1,ClopenCode.carrier_mem.mpr
    ⟨enumRawWord k,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,by simp,rfl⟩,hq⟩,
      hk.symm ▸ prefix_self_in_rawCylinder r n⟩⟩

theorem vanishing_insideOpen_remainder (U : Set Tape) (ou : IsOpen U)
    {e : ℝ≥0∞} (he : 0<e) : ∃ n,fairHaar (U\(insideOpenCodes U n).carrier)<e := by
  have anti : Antitone (fun n=>U\(insideOpenCodes U n).carrier) := by
    intro i j h x hx
    refine ⟨hx.1,fun hi=>hx.2 ?_⟩
    obtain ⟨p,hp,hm⟩ := ClopenCode.carrier_mem.mp hi
    exact ClopenCode.carrier_mem.mpr ⟨p,insideOpenCodes_mono U h hp,hm⟩
  have mid : (⋂ n,U\(insideOpenCodes U n).carrier)=∅ := by
    rw [←sdiff_iUnion,insideOpenCodes_cover U ou,sdiff_self]
  have mt := anti.measure_iInter
    (μ:=fairHaar) (fun n=>(ou.measurableSet.diff (insideOpenCodes U n).carrier_clopen.1.measurableSet).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩
  rw [mid,measure_empty] at mt
  exact iInf_lt_iff.mp (mt.symm.trans_lt he)

theorem fair_null_banned {P : Set Tape} (p0 : fairHaar P=0) (ε : ℕ→ℝ≥0∞)
    (pos : ∀ n,0<ε n) : ∃ bans : ℕ→ClopenCode,measureLegalBans ε bans ∧ P⊆⋃ n,(bans n).carrier := by
  obtain ⟨U,PU,uo,μU⟩ := P.exists_isOpen_lt_of_lt (ε 0) (by rw [p0]; exact pos 0)
  choose I hi using fun n=>vanishing_insideOpen_remainder U uo (pos (n+1))
  let J : ℕ→ℕ := fun n=>(Finset.range (n+1)).sup I+n
  have Ji (n : ℕ) : I n≤J n :=
    (Finset.le_sup (f:=I) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (Nat.le_add_right _ _)
  have Jn (n : ℕ) : n≤J n := Nat.le_add_left _ _
  let E : ℕ→Set Tape := fun n=>(insideOpenCodes U (J n)).carrier
  have step : ∀ n,fairHaar (U\E n)<ε (n+1) := by
    intro n
    apply lt_of_le_of_lt _ (hi n)
    apply measure_mono
    intro r hr
    refine ⟨hr.1,fun h=>hr.2 ?_⟩
    obtain ⟨p,hp,hm⟩ := ClopenCode.carrier_mem.mp h
    exact ClopenCode.carrier_mem.mpr ⟨p,insideOpenCodes_mono U (Ji n) hp,hm⟩
  let D : ℕ→Set Tape := fun n=>E n\(⋃ k : Fin n,E k)
  have cl (n : ℕ) : IsClopen (D n) :=
    (insideOpenCodes U (J n)).carrier_clopen.diff
      (isClopen_iUnion_of_finite fun k : Fin n=>(insideOpenCodes U (J k)).carrier_clopen)
  choose C hC using fun n=>exists_clopenCode (D n) (cl n)
  refine ⟨C,?_ ,?_⟩
  · intro n
    rw [hC]
    cases n with
    | zero =>
      exact ((measure_mono (sdiff_subset.trans (insideOpenCodes_subset U _))).trans μU.le)
    | succ n =>
      refine ((measure_mono (show D (n+1)⊆U\E n from fun r hr=>⟨
        insideOpenCodes_subset U _ hr.1,fun h=>hr.2 (mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_self n⟩,h⟩)⟩)).trans (step n).le)
  · intro r hr
    obtain ⟨n,hn⟩ := mem_iUnion.mp (insideOpenCodes_cover U uo ▸ PU hr)
    have h : r∈E n := by
      obtain ⟨p,hp,hm⟩ := ClopenCode.carrier_mem.mp hn
      exact ClopenCode.carrier_mem.mpr ⟨p,insideOpenCodes_mono U (Jn n) hp,hm⟩
    classical
    have ex : ∃ n,r∈E n := ⟨n,h⟩
    let m := Nat.find ex
    apply mem_iUnion.mpr
    refine ⟨m,?_⟩
    rw [hC]
    exact ⟨Nat.find_spec ex,fun hk=>by
      obtain ⟨k,p⟩ := mem_iUnion.mp hk
      exact (Nat.find_min ex k.isLt) p⟩

theorem measure_selection_positive_projection {R : Tape→Tape→Prop} (A : Set Tape)
    (ε : ℕ→ℝ≥0∞) (pos : ∀ n,0<ε n) (s : SelectionMeasureI)
    (win : MeasureSelectionWinningI R A ε s) :
    fairHaar {r | ∃ bans,measureLegalBans ε bans ∧ r=(fun n=>(measureSelectionBits s bans n).1)}≠0 := by
  intro impossible
  obtain ⟨C,Clegal,covers⟩ := fair_null_banned impossible ε pos
  have hr : (fun n=>(measureSelectionBits s C n).1)∈
      {r | ∃ bans,measureLegalBans ε bans ∧ r=(fun n=>(measureSelectionBits s bans n).1)} :=
    ⟨C,Clegal,rfl⟩
  obtain ⟨n,h⟩ := mem_iUnion.mp (covers hr)
  exact (win C Clegal).2.2 n h

#print axioms fair_null_banned
#print axioms measure_selection_positive_projection
end
end InvariantsUniversality.Chapter8.LocalSelection
