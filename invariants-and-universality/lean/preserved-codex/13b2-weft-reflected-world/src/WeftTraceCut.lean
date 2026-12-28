import WeftForceTrace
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
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}

theorem root_segment (h : V.sub R₀ R) :
    rootValue V Q₀ R₀ (segment V G R) x y ↔ rootValue V Q₀ R₀ G x y := by
  unfold rootValue
  apply exists_congr
  intro p
  apply and_congr_left
  intro _
  exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,h _ m.2⟩,m.2⟩⟩

theorem trace_segment {K : ZFCModel.{0}} (b : Inclusion V K) (e : Inclusion V E)
    (j : Inclusion K E) (h : ∀ x, j.j (b.j x) = e.j x) (a : V.sub R₀ R)
    (w : constraints V D) (r : V.Map f (C V) D) (z : K.obj) (m : K.mem z (C K)) :
    GraphTrace V Q₀ R₀ A f (segment V G R) b z ↔ GraphTrace V Q₀ R₀ A f G e (j.j z) := by
  unfold GraphTrace
  rw [and_iff_right m,and_iff_right (old_real j m)]
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun i =>
    imp_congr_right fun _ => ?_
  have l := point_absolute (constraints_up w b) ((b.mem _ _).mpr (r.2 _ i).1) j z
  rw [h] at l
  rw [l,root_segment a]

theorem trace_cut (sys : System V P L T D₀ φ ψ) (k : Cut V P V.omegaOne Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (r₀ : Cut V P (V.succ V.empty) R₀) (w : constraints V D) (r : V.Map f (C V) D)
    (z : (extension M g).obj) (t : GraphTrace V Q₀ R₀ A f G (checkInclusion M g) z) :
    ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        ∃ j : Inclusion (extension N h) (extension M g),
          (∀ i, j.j ((checkInclusion N h).j i) = (checkInclusion M g).j i) ∧
          ∃ p τ, p ∈ segment V G R ∧ j.j (h.name τ) = z ∧ TraceCondition N Q₀ R₀ A f τ p := by
  obtain ⟨a,R,i,n,c,l,h,j,b,y,m,rfl⟩ := positive_stage sys k M g z t.1
  let N := Cross.graph (cut_order sys.iter.orderOn l)
  obtain ⟨τ,rfl⟩ := as_name h y
  have a₀ := cut_inside r₀ l (one_sub (ord_mem V.laws.omegaOne_spec.1.1 i) n)
  have d := (trace_segment (checkInclusion N h) (checkInclusion M g) j b a₀ w r _ m).mpr t
  obtain ⟨p,k₀,u⟩ := trace_condition N h r d
  exact ⟨a,R,i,n,c,l,h,j,b,p,τ,k₀,rfl,u⟩

end IU13B2.Dyadic.InternalTree.Loom
