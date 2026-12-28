import ShuttleSequenceTail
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
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def ActualShorter (z : Generic (tripleOrder W) I) (B f : V.obj)
    (n m k : (Ext (factor_first z)).obj) :=
  ∃ P L T D₀ φ ψ, ∃ sys : System V P L T D₀ φ ψ, GroundResults sys ∧
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty,
    (∃ N Y U S, Mounted s N Y U S) ∧
    ∃ Q, ∃ c : Cut V P V.omegaOne Q,
      let M := Cross.graph (cut_order sys.iter.orderOn c)
      ∃ G, ∃ g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G,
        let E := extension M g
        let e := checkInclusion M g
        let y := factor_first z
        shares W z Q₀ R₀ G e ∧
        ∃ j : Inclusion (Ext y) E, (∀ x, j.j (ck y x) = e.j x) ∧
          j.j (Ext y).omegaOne = E.omegaOne ∧
          (∀ t, bothSigns E (j.j n) (j.j m) t E.omega ↔ GraphTrace V Q₀ R₀ B f G e t) ∧
          simultaneous E (j.j n) (j.j m) (j.j k) ∧
          (∀ x, E.mem x E.omegaOne → ∃ a, (Ext y).mem a (Ext y).omegaOne ∧ j.j a = x ∧
            E.app (j.j k) x = j.j ((Ext y).app k a)) ∧
          (readerConclusion sys B Q₀ R₀ ∨ ∀ t, ¬ bothSigns E (j.j n) (j.j m) t E.omega)

theorem actual_shorter [Countable V.obj] (z : Generic (tripleOrder W) I)
    (ch : CH V) (v : vertical V B)
    (a : Circuit V X Y Z F) (h : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i f) (w : constraints V D) (b : V.Map f (C V) D)
    {n m k α β₀ : (Ext (factor_first z)).obj} (p : signBank (factor_first z) B D f n m)
    (q : SignSequence (Ext (factor_first z)) n m α β₀ k) : ActualShorter z B f n m k := by
  obtain ⟨P,L,T,D₀,φ,ψ,sys⟩ := Construction.system V
  obtain ⟨Q₀,u⟩ := cut_exists V P V.empty
  obtain ⟨R₀,r⟩ := cut_exists V P (V.succ V.empty)
  have y := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1)
  obtain ⟨s,_,_,_,_,l⟩ := mount sys y u r
  obtain ⟨Q,o⟩ := cut_exists V P V.omegaOne
  let M := Cross.graph (cut_order sys.iter.orderOn o)
  obtain ⟨G,g,e,j,t,_,_,_,_,law,_,alt⟩ := signed_initial sys s l o M z v a h d c w b p
  have eq := (congrArg j.j (collapse_one (factor_first z))).symm.trans
    ((t V.omegaOne).trans (omega_one sys (.inl V.laws.omegaTwo_spec.2.1) o M g))
  obtain ⟨k₀,k₁⟩ := q.shared j eq
  exact ⟨_,_,_,_,_,_,sys,ground_results sys ch,_,_,s,⟨_,_,_,_,l⟩,_,o,G,g,e,j,t,eq,
    law,k₀,k₁,alt.imp_right And.left⟩

end IU13B2.Dyadic.InternalTree.Loom
