import WeftCutWitness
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

/-- The omega-one to countable portion of shortening. The family can
have any internal size. All its members are interpreted on the new real. -/
theorem countable_shortening [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (u : constraints V D) :
    inhabitedAt M D ↔
    ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
      let N := Cross.graph (cut_order sys.iter.orderOn l)
      ∃ p τ, demands N D τ p ∧ GivenName sys l N p τ := by
  constructor
  · rintro ⟨G,g,z,m⟩
    obtain ⟨a,R,i,e,c,l,_,_,_,p,τ,_,_,t⟩ := cut_witness sys k M g u z m
    exact ⟨a,R,i,e,c,l,p,τ,t,given_name sys l i _ t.1 (fun {_} h b => (t.2 h b).1)⟩
  rintro ⟨a,R,i,_,_,l,p,τ,t,_⟩
  let N := Cross.graph (cut_order sys.iter.orderOn l)
  obtain ⟨G,g,b⟩ := generate (internalOrder (cut_order sys.iter.orderOn l)) t.1
  obtain ⟨I,h,w⟩ := extend_cut sys.iter (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ i) l g
  let z := segment_generic sys.iter V.laws.omegaTwo_spec.2.1 k h
  have eq : segment V (segment V I Q) R = G :=
    (segment_twice l k (V.laws.omegaOne_spec.1.1.1 _ i)).trans w
  have r : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V (segment V I Q) R) :=
    eq.symm ▸ g
  exact ⟨_,z,fits_above M z N r u ⟨_,t.2 r (eq.symm ▸ b)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
