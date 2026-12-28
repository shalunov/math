import IU13BSparseOmegaOne

namespace IU13B1.Sparse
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

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


theorem active_middle (i : V.mem a d) (d₀ : V.mem d V.omegaTwo) (t : Cut V P d J)
    (h : Generic (internalOrder (cut_order s₀.it.orderOn t)) (segment V G J))
    (B₀ : Presentation (tripleOrder A₀))
    (u : Inclusion (s₀.world g) (extension (Cross.graph (cut_order s₀.it.orderOn t)) h))
    (p : ∀ x, u.j ((checkInclusion s₀.site (s₀.before g)).j x) =
      (checkInclusion (Cross.graph (cut_order s₀.it.orderOn t)) h).j x) :
    let O := Cross.graph (cut_order s₀.it.orderOn t)
    ∃ v : Inclusion (s₀.world g) (extension O h),
      (∀ x, real (s₀.world g) x → v.j x = u.j x) ∧
      ∃ j : Inclusion (extension B₀ z₀) (extension O h),
        ∀ x, j.j ((checkInclusion B₀ z₀).j x) = v.j x := by
  intro O
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun q => q.symm ▸ i)
  obtain ⟨v,c,_,eval⟩ := RealRun.below_compose O h s₀.site (s₀.before g)
    (segment_twice s₀.left t (o.1 _ i)).symm
  obtain ⟨F,visible,_⟩ := segment_object O h R
  rw [segment_twice s₀.right t sub] at visible
  obtain ⟨_,pres⟩ := RealRun.between s₀ g A₀ (checkInclusion O h) v eval visible
  obtain ⟨j,_,b,_⟩ := embed_extension B₀ z₀ pres
  refine ⟨v,?_,j,b⟩
  intro x hx
  exact RealRun.commute_real (checkInclusion O h) (checkInclusion s₀.site (s₀.before g))
    (checkInclusion s₀.site (s₀.before g)) u v (unit _) p c (fun _ => rfl) x hx

end IU13B1.Sparse
