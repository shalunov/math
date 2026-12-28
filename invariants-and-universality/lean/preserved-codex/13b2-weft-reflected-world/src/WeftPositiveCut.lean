import WeftForceFit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}

/-- A real in the omega-one extension belongs to a strictly positive
countable prefix, under the inclusion of this very restriction. -/
theorem positive_stage (sys : System V P L T D₀ φ ψ) (k : Cut V P V.omegaOne Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (x : (extension M g).obj) (m : (extension M g).mem x (C (extension M g))) :
    ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        let E := extension N h
        ∃ j : Inclusion E (extension M g),
          (∀ i, j.j ((checkInclusion N h).j i) = (checkInclusion M g).j i) ∧
          ∃ y, E.mem y (C E) ∧ j.j y = x := by
  obtain ⟨τ,rfl⟩ := as_name g x
  obtain ⟨a,R,i,n,l,A,b,π,d,r,v,w,u,t⟩ := nonempty_reader sys k M τ g
  have o := V.laws.omegaOne_spec.1.1
  have h := earlier_generic sys.iter o k l (o.1 _ i)
    (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ i) g
  refine ⟨a,R,i,n,below_one i,l,h,?_⟩
  intro N E
  let e := checkInclusion N h
  obtain ⟨j,q,_⟩ := segment_inclusion M g N h
  obtain ⟨s,_,c⟩ := real_stream (M := N) h w.domain
  obtain ⟨y,y₀,z⟩ := scan_real E (e.j π) (e.j v) s
  refine ⟨j,q,y,y₀,digit_equality e (checkInclusion M g) j q y₀ m ?_⟩
  intro n m
  change E.mem (e.j n) y ↔ (extension M g).mem (IU11121.Extension.check M g n) (g.name τ)
  rw [w.digit g ((w.test G).mpr u) n m,t]
  have mn : E.mem (e.j n) E.omega := e.natural ▸ (e.mem _ _).mpr m
  exact (z _ mn).trans (c.scan _)

end IU13B2.Dyadic.InternalTree.Loom
