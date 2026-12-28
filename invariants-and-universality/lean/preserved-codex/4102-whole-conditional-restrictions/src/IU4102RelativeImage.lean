import IU4102JointJointProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w u v P D : V}

/-- Only the first projection must be open and onto on the closed
space. The other projection need only meet the specified tests in
every relative cylinder. -/
theorem StreamProduct.relativeImage (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (closed : ClosedCodes w P)
    (cover : ∀ x, maps x w w → ∃ s, s ∈ P ∧ val u s x)
    (left : Spread w u P)
    (enough : ∀ r d, r ∈ P → d ∈ w →
      ∃ s y, s ∈ P ∧ SameWord r s d ∧ val v s y ∧ Passes w D y)
    (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      ∃ s y, s ∈ P ∧ val u s x ∧ val v s y ∧ Passes w D y := by
  obtain ⟨z,gz,_⟩ := passRealTests H hw ad tests
  obtain ⟨s,sp,_⟩ := cover z gz
  have live : ∃ s, s ∈ P := ⟨s,sp⟩
  obtain ⟨g,glob,run,fix⟩ := greedyMap H hw P
  have inP {r q : V} (rq : val g r q) : q ∈ P :=
    closed.2 q (typed glob rq).2 (((run _ _).mp rq).2.approx H hw closed.1 live)
  obtain ⟨f,first,rf⟩ := left.project H hw closed live prod.openProjection glob run
  have full : onto f (RealStream w) := by
    intro x gx
    obtain ⟨r,rp,rx⟩ := cover _ gx
    exact ⟨r,(rf _ _).mpr ⟨r,fix r (closed.1 r rp) rp,rx⟩⟩
  let meets := fun i r => ∃ q y, val g r q ∧ val v q y ∧ row D i y
  let entry := fun i U : V => ∀ r, r ∈ U ↔ meets i r
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨T,tt,read⟩ := codedGraph (A := el w)
    (T := fun U => (∀ r, r ∈ U → maps r w w) ∧ RealOpen w U ∧ RealDense w U)
    H ⟨w,fun _ => Iff.rfl⟩ entry
    (.all (iffF (.mem 0 1) (ex (ex (both (valF 5 2 1) (both (valF 6 1 0) (rowF 7 4 0)))))))
    (push g (push v fun _ => D))
    (by intros; simp only [entry,meets,sat,iffS,exS,andS,valS,rowS,push]) (by
      intro i iw
      obtain ⟨U,hU⟩ := sep H X (meets i)
        (ex (ex (both (valF 3 2 1) (both (valF 4 1 0) (rowF 5 6 0)))))
        (push g (push v (push D fun _ => i)))
        (by intro; simp only [meets,exS,andS,valS,rowS,push])
      have eq : entry i U := by
        intro r
        refine (hU r).trans (and_iff_right_of_imp ?_)
        rintro ⟨q,_,rq,_⟩
        exact (hX _).mpr (typed glob rq).1
      refine ⟨U,⟨fun _ h => (hX _).mp ((hU _).mp h).1,?_,?_⟩,
        fun U' => ⟨fun h => ext H fun r => (h r).trans (eq r).symm,fun e => e.symm ▸ eq⟩⟩
      · intro r ru
        obtain ⟨q,y,rq,qy,iy⟩ := (eq r).mp ru
        obtain ⟨d,dw,stay⟩ := prod.swap.openProjection.pullOpen tests qy iy
        refine ⟨d,dw,?_⟩
        intro b gb rb
        obtain ⟨l,bl⟩ := total glob gb
        obtain ⟨t,lt⟩ := total prod.snd (typed glob bl).2
        have ql := ((run _ _).mp rq).2.causal H hw (typed glob rq).1 ((run _ _).mp bl).2 dw rb
        exact (eq b).mpr ⟨l,t,bl,lt,stay l t lt ql⟩
      intro r d gr dw
      obtain ⟨q,rq⟩ := total glob gr
      obtain ⟨l,y,lp,ql,ly,ok⟩ := enough q d (inP rq) dw
      obtain ⟨b,gb,rb,out⟩ := ((run _ _).mp rq).2.follow H hw gr (closed.1 _ lp) lp dw ql
      exact ⟨b,gb,rb,(eq b).mpr ⟨l,y,(run _ _).mpr ⟨gb,out⟩,ly,ok i iw⟩⟩)
  obtain ⟨A,ta,get⟩ := first.imageTests H hw ad full tt
  refine ⟨A,ta,?_⟩
  intro x gx px
  obtain ⟨r,rx,pr⟩ := get x gx px
  obtain ⟨q,rq,qx⟩ := (rf _ _).mp rx
  obtain ⟨y,qy⟩ := total prod.snd (typed glob rq).2
  refine ⟨q,y,inP rq,qx,qy,?_⟩
  intro i iw
  obtain ⟨U,iU,rU⟩ := pr i iw
  obtain ⟨l,t,rl,lt,it⟩ := (((read _ _).mp iU).2 r).mp rU
  cases unique glob rq rl
  exact (unique prod.snd lt qy) ▸ it

#print axioms StreamProduct.relativeImage
end IU4102.Native
