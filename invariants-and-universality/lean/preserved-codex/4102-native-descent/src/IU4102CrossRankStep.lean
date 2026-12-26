import IU4102CrossSuccessor
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

structure CodeCrossMap (C E C' E' i T : V) : Prop where
  graph : graph T (row C i) (row C' i)
  reflects : ∀ x y u v, val T x u → val T y v → (rel E' i u v ↔ rel E i x y)

def crossMapGraphF (C C' i T : Nat) : F :=
  both (.all (.imp (.mem 0 (T+1)) (ex (ex
    (both (rowF (C+3) (i+3) 1) (both (rowF (C'+3) (i+3) 0) (pairF 2 1 0)))))))
    (.all (.imp (rowF (C+1) (i+1) 0) (totalF (T+1) 0)))

theorem crossMapGraphS (s : Nat → V) (C C' i T : Nat) :
    sat (crossMapGraphF C C' i T) s ↔ graph (s T) (row (s C) (s i)) (row (s C') (s i)) := by
  simp only [crossMapGraphF,graph,sat,andS,exS,rowS,pairS,totalS,push]

def codeCrossMapF (C E C' E' i T : Nat) : F :=
  both (crossMapGraphF C C' i T) <| .all <| .all <| .all <| .all <|
    .imp (valF (T+4) 3 1) <| .imp (valF (T+4) 2 0) <|
      iffF (relF (E'+4) (i+4) 1 0) (relF (E+4) (i+4) 3 2)

theorem codeCrossMapS (s : Nat → V) (C E C' E' i T : Nat) :
    sat (codeCrossMapF C E C' E' i T) s ↔ CodeCrossMap (s C) (s E) (s C') (s E') (s i) (s T) := by
  rw [show CodeCrossMap (s C) (s E) (s C') (s E') (s i) (s T) ↔
      graph (s T) (row (s C) (s i)) (row (s C') (s i)) ∧
      (∀ x y u v, val (s T) x u → val (s T) y v →
        (rel (s E') (s i) u v ↔ rel (s E) (s i) x y)) from ⟨fun h => ⟨h.graph,h.reflects⟩,fun h => ⟨h.1,h.2⟩⟩]
  simp only [codeCrossMapF,andS,crossMapGraphS,sat,valS,iffS,relS,push]

/-- A supplied bank of coordinate plans records only cofinal rung
routing. It has no access to the values being transported. -/
structure CoordinatePlanBank (a L L' Plan : V) : Prop where
  family : fam Plan (fun r => le r a ∧ lim r)
  exactPlan : ∀ r G, val Plan r G → CoordinateHighMap r L L' G

def CrossStageValue (w L L' A C' Plan i R x y : V) : Prop :=
  (void i ∧ y = x) ∨
    (∃ j B, succ j i ∧ val R j B ∧ CrossSuccessorCode w C' j B x y) ∨
    (lim i ∧ ∃ G, val Plan i G ∧ CrossLimitCode w i L L' A R G x y)

def crossStageValueF (w L L' A C' Plan i R x y : Nat) : F :=
  alt (both (voidF i) (.eq y x)) <|
    alt (ex <| ex <| both (succF 1 (i+2)) <|
      both (valF (R+2) 1 0) (crossSuccessorCodeF (w+2) (C'+2) 1 0 (x+2) (y+2))) <|
    both (limF i) (ex (both (valF (Plan+1) (i+1) 0)
      (crossLimitCodeF (w+1) (i+1) (L+1) (L'+1) (A+1) (R+1) 0 (x+1) (y+1))))

theorem crossStageValueS (s : Nat → V) (w L L' A C' Plan i R x y : Nat) :
    sat (crossStageValueF w L L' A C' Plan i R x y) s ↔ CrossStageValue
      (s w) (s L) (s L') (s A) (s C') (s Plan) (s i) (s R) (s x) (s y) := by
  simp only [crossStageValueF,CrossStageValue,orS,andS,voidS,sat,exS,succS,valS,crossSuccessorCodeS,
    limS,crossLimitCodeS,push]

theorem crossStageValueTotal (H : ZF V) {w a i L L' C E Q C' E' Q' A Plan R x : V}
    (hw : omega w) (ha : ord a) (ia : le i a)
    (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (plan : CoordinatePlanBank a L L' Plan) (pre : BelowCrossMaps i C E C' E' R)
    (cx : row C i x) :
    ∃ y, row C' i y ∧ ∀ v, CrossStageValue w L L' A C' Plan i R x v ↔ v = y := by
  by_cases z : void i
  · have cy := (zeroCode t' ia z).mpr ((zeroCode t ia z).mp cx)
    refine ⟨x,cy,fun v => ⟨?_,fun e => .inl ⟨z,e⟩⟩⟩
    rintro (⟨_,e⟩|⟨j,_,s,_,_⟩|⟨li,_⟩)
    · exact e
    · exact (z j (succMem s)).elim
    · exact (li.1 z).elim
  by_cases s : ∃ j, succ j i
  · obtain ⟨r,ri⟩ := s
    obtain ⟨B,rB⟩ := total pre.family (succMem ri)
    obtain ⟨y,cy,e⟩ := actualCrossSuccessorCode H t t' ia ri (pre.types r B rB) cx
    refine ⟨y,cy,fun v => ⟨?_,fun same => .inr (.inl ⟨r,B,ri,rB,(e v).mpr same⟩)⟩⟩
    rintro (⟨zz,_⟩|⟨r',B',s,rb,step⟩|⟨li,_⟩)
    · exact (z zz).elim
    · have e' := succUniq H s ri
      subst r'
      have e' := unique pre.family rb rB
      subst B'
      exact (e v).mp step
    · exact (li.2 ⟨r,ri⟩).elim
  · have li : lim i := ⟨z,s⟩
    obtain ⟨G,iG⟩ := total plan.family (x := i) ⟨ia,li⟩
    obtain ⟨y,cy,e⟩ := actualCrossLimitCode H hw ha ia li old new t t' gA tA pre (plan.exactPlan i G iG) cx
    refine ⟨y,cy,fun v => ⟨?_,fun same => .inr (.inr ⟨li,G,iG,(e v).mpr same⟩)⟩⟩
    rintro (⟨zz,_⟩|⟨r,_,s',_,_⟩|⟨_,G',iG',step⟩)
    · exact (z zz).elim
    · exact (s ⟨r,s'⟩).elim
    · have e' := unique plan.family iG' iG
      subst G'
      exact (e v).mp step

theorem crossStageValueKernel (H : ZF V)
    {w a i L L' C E Q C' E' Q' A Plan R x y x' y' : V}
    (hw : omega w) (ha : ord a) (ia : le i a)
    (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (plan : CoordinatePlanBank a L L' Plan) (pre : BelowCrossMaps i C E C' E' R)
    (cx : row C i x) (cy : row C i y) (cx' : row C' i x') (cy' : row C' i y')
    (sX : CrossStageValue w L L' A C' Plan i R x x') (sY : CrossStageValue w L L' A C' Plan i R y y') :
    rel E' i x' y' ↔ rel E i x y := by
  by_cases z : void i
  · have base {u v : V} (s : CrossStageValue w L L' A C' Plan i R u v) : v = u := by
      rcases s with ⟨_,e⟩|⟨j,_,s,_,_⟩|⟨li,_⟩
      · exact e
      · exact (z j (succMem s)).elim
      · exact (li.1 z).elim
    have e := base sX
    have e' := base sY
    subst x'; subst y'
    have zero {L₀ C₀ E₀ Q₀ : V} (tw : tower w a L₀ C₀ E₀ Q₀)
        (cu : row C₀ i x) (cv : row C₀ i y) : rel E₀ i x y ↔ x = y := by
      constructor
      · intro h
        rcases ((relSame H tw ia).mp h).2.2 with ⟨_,e⟩|⟨r,rs,_,_⟩|⟨l,_⟩
        · exact e
        · exact (z r (succMem rs)).elim
        · exact (l.1 z).elim
      · exact fun e => (relSame H tw ia).mpr ⟨cu,cv,.inl ⟨z,e⟩⟩
    exact (zero t' cx' cy').trans (zero t cx cy).symm
  by_cases s : ∃ j, succ j i
  · obtain ⟨r,ri⟩ := s
    obtain ⟨B,rB⟩ := total pre.family (succMem ri)
    have at' {u v : V} (s : CrossStageValue w L L' A C' Plan i R u v) :
        CrossSuccessorCode w C' r B u v := by
      rcases s with ⟨zz,_⟩|⟨r',B',s,rb,st⟩|⟨li,_⟩
      · exact (z zz).elim
      · have e := succUniq H s ri
        subst r'
        exact (unique pre.family rb rB) ▸ st
      · exact (li.2 ⟨r,ri⟩).elim
    exact actualCrossSuccessorKernel H t t' ia ri (pre.types r B rB)
      (fun x y u v => pre.exactRead r B x y u v rB) cx cy (at' sX) (at' sY)
  · have li : lim i := ⟨z,s⟩
    obtain ⟨G,iG⟩ := total plan.family (x := i) ⟨ia,li⟩
    have at' {u v : V} (s' : CrossStageValue w L L' A C' Plan i R u v) :
        CrossLimitCode w i L L' A R G u v := by
      rcases s' with ⟨zz,_⟩|⟨r,_,s',_,_⟩|⟨_,G',iG',st⟩
      · exact (z zz).elim
      · exact (s ⟨r,s'⟩).elim
      · exact (unique plan.family iG' iG) ▸ st
    exact actualCrossLimitKernel H hw ha ia li old new t t' gA tA pre (plan.exactPlan i G iG)
      cx cy cx' cy' (at' sX) (at' sY)

end IU4102.Native
