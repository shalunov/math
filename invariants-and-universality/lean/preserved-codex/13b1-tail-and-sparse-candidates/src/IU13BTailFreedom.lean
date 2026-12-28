import IU13BTailJoin
import IU13BTailAssign
import IU13BTailForced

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


include z₀
theorem freedom [Countable V.obj] (m : Mounted s₀ X Y U H)
    (o : V.Ordinal d) (i : V.mem a d) (t : Cut V P d J)
    {Y₀ f₀ q₀ : (s₀.world g).obj}
    (w : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
    (B : Presentation (internalOrder (tail_order _ (cut_order s₀.it.orderOn t) w)))
    (j : GraphName B ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₀)
    (k : (s₀.world g).mem q₀ Y₀) :
    let K := s₀.world g
    ∃ D, K.AtMost D K.omega ∧ K.sub D (C K) ∧ Short.Free B f₀ q₀ D := by
  intro K
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨p,vp,rfl⟩ := (w _).mp k
  obtain ⟨q,u⟩ := prefix_exists V p (V.succ a)
  obtain ⟨q₀,_,_,_⟩ := (cut_projection s₀.it o t).restrict _ s₀.next _ _ vp.1 u
  have r₀ := (s₀.right _).mpr ⟨((t _).mp q₀).1,prefix_early u⟩
  have vq : Viable V P a (segment V G Q) q := by
    obtain ⟨_,x,h,b⟩ := vp
    exact ⟨((t _).mp q₀).1,x,h,(Bank13B2.shorten u (fun _ f => (V.mem_succ _ _).mpr (.inl f))).mpr b⟩
  obtain ⟨D,c,l,fresh⟩ := assign s₀ g A₀ z₀ m r₀ vq
  refine ⟨D,c,l,?_⟩
  intro x y hx hy ne
  obtain ⟨r,f,b,s,slot⟩ := fresh x y hx hy ne
  obtain ⟨j₀,j₁,j₂,j₃⟩ := join s₀ g o i t vp.1 u f s b
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun z => z.symm ▸ i)
  have rj := cut_inside s₀.right t sub _ f
  have h := (w _).mpr ⟨j₀,j₁,rfl⟩
  have r' := (w _).mpr ⟨r,⟨rj,s.2⟩,rfl⟩
  refine ⟨e.j j₀,⟨h,k,(e.graph _ _ _).mpr j₂⟩,?_⟩
  intro F z₁ l₀
  exact (j z₁ _ _ hx hy).mpr ⟨e.j r,z₁.weaker _ l₀ _ ⟨h,r',(e.graph _ _ _).mpr j₃⟩,slot⟩

end IU13B1.Tail
