import IU13BTailBase
import IU13BTailPull

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

def Over (X : (s₀.world g).obj) :=
  let e := checkInclusion s₀.site (s₀.before g)
  let b := factor_first z₀
  ∃ d, V.mem a d ∧ V.mem d V.omegaTwo ∧ V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ t : Cut V P d J,
      ∃ h : Generic (internalOrder (cut_order s₀.it.orderOn t)) (segment V G J),
      let O := Cross.graph (cut_order s₀.it.orderOn t)
      ∃ Y, ∃ v : Carrier e J a (segment V G Q) Y,
      let o := tail_order e (cut_order s₀.it.orderOn t) v
      let B := Cross.graph o
      ∃ u : Generic (internalOrder o) (projected e (segment V G J)),
      let W := extension B u
      let k := checkInclusion B u
      (∃ j : Inclusion W (extension O h), Function.Surjective j.j ∧
         j.j (filterObj B u) = filterObj O h ∧
         ∀ x, j.j (k.j (e.j x)) = (checkInclusion O h).j x) ∧
      FactorTower k A₀ z₀ ∧
      ∃ T B' U, (∀ r, W.mem r T ↔ CantorOpen W r) ∧ Generated W (C W) T B' ∧ W.mem U B' ∧
        ∀ x y, (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y) →
          (W.mem (k.j x) U ↔ (s₀.world g).atPair X x y)

theorem over {X : (s₀.world g).obj} (l : RealRun.Later s₀ g A₀ z₀ X) : Over s₀ g A₀ z₀ X := by
  obtain ⟨d,i,d₀,cf,J,t,h,l₀,_,k,_,T',B',U,top,σ,event,trace⟩ := l
  let e := checkInclusion s₀.site (s₀.before g)
  let O := Cross.graph (cut_order s₀.it.orderOn t)
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun q => q.symm ▸ i)
  have c : Cut V J a Q := fun x => ⟨fun z =>
    ⟨cut_inside s₀.left t (o.1 _ i) _ z,((s₀.left _).mp z).2⟩,fun z =>
      (s₀.left _).mpr ⟨((t _).mp z.1).1,z.2⟩⟩
  have r : segment V G Q = segment V (segment V G J) Q := (segment_twice s₀.left t (o.1 _ i)).symm
  obtain ⟨u,m,_,eval⟩ := RealRun.below_compose O h s₀.site (s₀.before g) r
  obtain ⟨F,visible,_⟩ := segment_object O h R
  rw [segment_twice s₀.right t sub] at visible
  obtain ⟨_,pres⟩ := RealRun.between s₀ g A₀ (checkInclusion O h) u eval visible
  obtain ⟨Y,v,w,j,onto,eq,y,_⟩ := quotient_extension (cut_order s₀.it.orderOn t)
    (cut_projection s₀.it o t) s₀.here c s₀.site (s₀.before g) h r O u m
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn t) v)
  let b := checkInclusion B w
  obtain ⟨_,p⟩ := pull_filter b u j eq onto pres
  obtain ⟨T₁,B₁,U₁,t₁,σ₁,u₁,ev⟩ := pull_event b u j eq onto top σ event
  refine ⟨d,i,d₀,cf,J,t,h,Y,v,w,⟨j,onto,y,fun x => (eq _).trans (m x)⟩,
    factor_tower A₀ z₀ p,T₁,B₁,U₁,t₁,σ₁,u₁,?_⟩
  intro x z atp
  obtain ⟨p,hp,edge⟩ := (f_bit (factor_first z₀) _ _).mp atp
  have hx := (IU13B2.Dyadic.inputs ((factor_first z₀).valid p hp) edge).1
  have q := ev _ (real_image b hx)
  rw [eq] at q
  have eq' : u.j x = l₀.j x := by
    apply tape_eq (checkInclusion O h) e u m (real_image l₀ hx) hx
    intro n _
    rw [←k,l₀.mem]
  rw [eq'] at q
  exact q.symm.trans (trace x z atp)

end IU13B1.Tail
