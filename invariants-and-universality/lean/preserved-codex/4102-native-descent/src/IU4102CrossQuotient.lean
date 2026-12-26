import IU4102CrossRankRecursion
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem crossCodeMapDescends (H : ZF V)
    {w a L L' C E Q C' E' Q' i B : V}
    (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q') (ia : le i a)
    (b : CodeCrossMap C E C' E' i B) :
    emb (row Q i) (row Q' i) := by
  by_cases z : void i
  · have eq := funext fun x => propext ((zeroRow H t ia z x).trans (zeroRow H t' ia z x).symm)
    obtain ⟨I,gI,eI⟩ := idGraph H (rowSet t.2.2.1 ia) (fun _ h => h)
    exact ⟨I,eq ▸ gI,fun x y v xv yv => ((eI x v).mp xv).2.symm.trans ((eI y v).mp yv).2⟩
  obtain ⟨q,gq,oq,eq,_⟩ := quotientMap H t old ha ia z
  obtain ⟨r,gr,_,er,_⟩ := quotientMap H t' new ha ia z
  obtain ⟨p,gp,ep⟩ := chain H b.graph gr
  have e (x y : V) (cx : row C i x) (cy : row C i y) :
      kernel p x y ↔ kernel q x y := by
    obtain ⟨u,xu⟩ := total b.graph cx
    obtain ⟨v,yv⟩ := total b.graph cy
    have join : kernel p x y ↔ kernel r u v := by
      constructor
      · rintro ⟨z,xz,yz⟩
        obtain ⟨u',xu',ur⟩ := (ep x z).mp xz
        obtain ⟨v',yv',vr⟩ := (ep y z).mp yz
        exact ⟨z,(unique b.graph xu' xu) ▸ ur,(unique b.graph yv' yv) ▸ vr⟩
      · rintro ⟨z,uz,vz⟩
        exact ⟨z,(ep x z).mpr ⟨u,xu,uz⟩,(ep y z).mpr ⟨v,yv,vz⟩⟩
    exact join.trans ((er u v (typed b.graph xu).2 (typed b.graph yv).2).trans
      ((b.reflects x y u v xu yv).trans (eq x y cx cy).symm))
  obtain ⟨F',gF,eF⟩ := descend H (rowSet t.2.2.1 ia) gq oq gp (by
    rintro x y ⟨j,xj,yj⟩
    exact (e x y (typed gq xj).1 (typed gq yj).1).mpr ⟨j,xj,yj⟩)
  refine ⟨F',gF,?_⟩
  intro u v z uz vz
  obtain ⟨x,xu,xz⟩ := (eF u z).mp uz
  obtain ⟨y,yv,yz⟩ := (eF v z).mp vz
  exact (kerEq gq xu yv).mp ((e x y (typed gq xu).1 (typed gq yv).1).mp ⟨z,xz,yz⟩)

theorem crossedOrdinalQuotients (H : ZF V) {w a L L' C E Q C' E' Q' A Plan : V}
    (hw : omega w) (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (plan : CoordinatePlanBank a L L' Plan) :
    ∀ i, le i a → emb (row Q i) (row Q' i) := by
  obtain ⟨F',gF,eF⟩ := actualCrossRankRecursion H hw ha old new t t' gA tA plan
  intro i ia
  obtain ⟨B,iB⟩ := total gF ia
  exact crossCodeMapDescends H ha old new t t' ia (eF i B iB)

end IU4102.Native
