import IU4102CrossRankStep
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def CrossRankStage (w L L' C E C' E' A Plan i R T : V) : Prop :=
  CodeCrossMap C E C' E' i T ∧
    ∀ x y, val T x y ↔ row C i x ∧ CrossStageValue w L L' A C' Plan i R x y

def crossRankStageF (w L L' C E C' E' A Plan i R T : Nat) : F :=
  both (codeCrossMapF C E C' E' i T) <| .all <| .all <| iffF (valF (T+2) 1 0)
    (both (rowF (C+2) (i+2) 1)
      (crossStageValueF (w+2) (L+2) (L'+2) (A+2) (C'+2) (Plan+2) (i+2) (R+2) 1 0))

theorem crossRankStageS (s : Nat → V) (w L L' C E C' E' A Plan i R T : Nat) :
    sat (crossRankStageF w L L' C E C' E' A Plan i R T) s ↔ CrossRankStage
      (s w) (s L) (s L') (s C) (s E) (s C') (s E') (s A) (s Plan) (s i) (s R) (s T) := by
  simp only [crossRankStageF,CrossRankStage,andS,codeCrossMapS,sat,iffS,valS,rowS,crossStageValueS,push]

theorem actualCrossRankStep (H : ZF V) {w a i L L' C E Q C' E' Q' A Plan R : V}
    (hw : omega w) (ha : ord a) (ia : le i a)
    (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (plan : CoordinatePlanBank a L L' Plan) (pre : BelowCrossMaps i C E C' E' R) :
    ∃ T, ∀ S, CrossRankStage w L L' C E C' E' A Plan i R S ↔ S = T := by
  have spec (x : V) (cx : row C i x) :=
    crossStageValueTotal H hw ha ia old new t t' gA tA plan pre cx
  obtain ⟨T,gT,eT⟩ := makeGraph H (rowSet t.1 ia) (CrossStageValue w L L' A C' Plan i R)
    (ex (both (pairF 1 2 0) (crossStageValueF 3 4 5 6 7 8 9 10 2 0)))
    (push w (push L (push L' (push A (push C' (push Plan (push i fun _ => R)))))))
    (by intros; simp only [exS,andS,pairS,crossStageValueS,push])
    (by
      intro x y cx h
      obtain ⟨v,cv,ev⟩ := spec x cx
      exact ((ev y).mp h).symm ▸ cv)
    (by intro x cx; obtain ⟨v,_,ev⟩ := spec x cx; exact ⟨v,ev⟩)
  have core : CodeCrossMap C E C' E' i T := by
    refine ⟨gT,?_⟩
    intro x y u v xu yv
    obtain ⟨cx,sx⟩ := (eT x u).mp xu
    obtain ⟨cy,sy⟩ := (eT y v).mp yv
    exact crossStageValueKernel H hw ha ia old new t t' gA tA plan pre cx cy
      (typed gT xu).2 (typed gT yv).2 sx sy
  exact ⟨T,fun S => ⟨fun ⟨c,e⟩ => graphValUnique H c.graph gT (fun x y => (e x y).trans (eT x y).symm),
    fun e => e.symm ▸ ⟨core,eT⟩⟩⟩

def crossRankProgram : F := crossRankStageF 3 4 5 6 7 8 9 10 11 1 2 0

def crossRankEnvironment (w L L' C E C' E' A Plan : V) : Nat → V :=
  push w (push L (push L' (push C (push E (push C' (push E' (push A fun _ => Plan)))))))

theorem crossRankProgramRead (w L L' C E C' E' A Plan i R T : V) :
    FuncStep crossRankProgram (crossRankEnvironment w L L' C E C' E' A Plan) i R T ↔
      CrossRankStage w L L' C E C' E' A Plan i R T := by
  simp only [crossRankProgram,crossRankEnvironment,FuncStep,crossRankStageS,push]

/-- The common-ordinal cross-tower recursion uses a frozen bank of
purely ordinal coordinate routings. No conclusion-shaped assumption
about reals or the original quotient values is introduced. -/
theorem actualCrossRankRecursion (H : ZF V) {w a L L' C E Q C' E' Q' A Plan : V}
    (hw : omega w) (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (plan : CoordinatePlanBank a L L' Plan) :
    ∃ F, fam F (fun r => le r a) ∧ ∀ i T, val F i T → CodeCrossMap C E C' E' i T := by
  let env := crossRankEnvironment w L L' C E C' E' A Plan
  have steps : RecTotal crossRankProgram env a := by
    intro i R ia rec
    have mapsF' : BelowCrossMaps i C E C' E' R := by
      have core (j B : V) (jb : val R j B) : CodeCrossMap C E C' E' j B := by
        obtain ⟨r,_,e⟩ := rec.2 j B (typed rec.1 jb).1 jb
        exact ((crossRankProgramRead w L L' C E C' E' A Plan j r B).mp e).1
      exact ⟨rec.1,fun j B v => (core j B v).graph,fun j B x y x' y' v =>
        (core j B v).reflects x y x' y'⟩
    obtain ⟨T,eT⟩ := actualCrossRankStep H hw ha ia old new t t' gA tA plan mapsF'
    exact ⟨T,fun U => (crossRankProgramRead w L L' C E C' E' A Plan i R U).trans (eT U)⟩
  obtain ⟨F,hF⟩ := internalFunctionalRecursion H ha steps a (.inr rfl)
  have below (i T : V) (it : val F i T) : CodeCrossMap C E C' E' i T :=
    let ⟨r,_,e⟩ := hF.2 i T (typed hF.1 it).1 it
    ((crossRankProgramRead w L L' C E C' E' A Plan i r T).mp e).1
  obtain ⟨Top,tTop⟩ := steps a F (.inr rfl) hF
  have top := ((crossRankProgramRead w L L' C E C' E' A Plan a F Top).mp ((tTop Top).mpr rfl)).1
  obtain ⟨alt,ap⟩ := appendExists H F a Top
  refine ⟨alt,⟨?_,?_⟩,?_⟩
  · intro p hp
    rcases (ap p).mp hp with fp|pp
    · obtain ⟨i,T,ia,_,pair'⟩ := hF.1.1 p fp
      exact ⟨i,T,.inl ia,trivial,pair'⟩
    · exact ⟨a,Top,.inr rfl,trivial,pp⟩
  · intro i ia
    rcases ia with ia|e
    · obtain ⟨u,e⟩ := hF.1.2 i ia
      exact ⟨u,fun v => (appendRead H ap).trans ⟨
        fun q => q.elim ((e v).mp) (fun q' => (noSelfMem H a (q'.1 ▸ ia)).elim),
        fun vv => .inl ((e v).mpr vv)⟩⟩
    · subst i
      exact ⟨Top,fun v => (appendRead H ap).trans ⟨
        fun q => q.elim (fun fv => (noSelfMem H a (typed hF.1 fv).1).elim) And.right,
        fun vv => .inr ⟨rfl,vv⟩⟩⟩
  · intro i T it
    rcases (appendRead H ap).mp it with v|⟨e,e'⟩
    · exact below i T v
    · subst i; subst T
      exact top

end IU4102.Native
