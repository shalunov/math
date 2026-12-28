import RelayShareCut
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def jointReader (sys : System V P L T D₀ φ ψ) (A D f Q₀ R₀ : V.obj) :=
  ∃ J Q, V.mem J V.omegaOne ∧ V.mem V.empty J ∧ Count V J ∧ ∃ c : Cut V P J Q,
    let M := Cross.graph (cut_order sys.iter.orderOn c)
    ∃ τ p r q, TraceCondition M Q₀ R₀ A f τ p ∧ readsGraph M r Q₀ R₀ p q τ ∧
      definedByReader M r A ∧
      ∃ I, ∃ g : Generic (internalOrder (cut_order sys.iter.orderOn c)) I,
        p ∈ I ∧ GraphTrace V Q₀ R₀ A f I (checkInclusion M g) (g.name τ) ∧
        ∀ W : Stock V, ∃ z : Generic (tripleOrder W) (rootPush V Q₀ R₀ I),
          shares W z Q₀ R₀ I (checkInclusion M g) ∧
          let y := factor_first z
          ∃ n m, signBank y A D f n m ∧
            ∃ j : Inclusion (Ext y) (extension M g), (∀ x, j.j (ck y x) = (checkInclusion M g).j x) ∧
              bothSigns (extension M g) (j.j n) (j.j m) (g.name τ) (extension M g).omega

theorem jointReader.reader (sys : System V P L T D₀ φ ψ)
    (r : jointReader sys A D f Q₀ R₀) : readerConclusion sys A Q₀ R₀ := by
  obtain ⟨J,Q,j,n,k,c,τ,p,r,q,_,a,h,_⟩ := r
  exact ⟨J,Q,j,n,k,c,r,p,q,τ,a,h⟩

theorem signed_short [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (v : vertical V A) (a : Circuit V X Y U F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i f) (w : constraints V D) (b : V.Map f (C V) D)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {x : (extension (Cross.graph sys.iter.orderOn) g).obj}
    (h : GraphTrace V Q₀ R₀ A f G (checkInclusion (Cross.graph sys.iter.orderOn) g) x) :
    jointReader sys A D f Q₀ R₀ := by
  obtain ⟨J,Q,j,o,k,l,p,τ,t,I,g',p₀,tr⟩ := one_witness sys s m w b g h
  let M := Cross.graph (cut_order sys.iter.orderOn l)
  obtain ⟨t₀,q,B,m₀,u₀⟩ := two_tests sys l j o s m M t
  obtain ⟨y,y',y₀,y₁,v₀⟩ := repair_tests d v (paired_tests a u d c u₀)
  obtain ⟨z₀,e⟩ := evaluator_code d a u K
  refine ⟨J,Q,j,o,k,l,τ,p,t₀,q,t,m₀,⟨π,z₀,y,y',d,e.1,y₀,y₁,?_⟩,I,g',p₀,tr,?_⟩
  · intro i' j' i₀ j₀
    have x₀ := v₀ _ _ i₀ j₀
    exact ⟨x₀.1.trans (marked_eq e _ _ _ _ _ _ _).symm,x₀.2.trans (marked_eq e _ _ _ _ _ _ _).symm⟩
  intro W
  obtain ⟨z,sz⟩ := share_cut s m W l j o M g'
  obtain ⟨n,n',bank⟩ := sign_bank (factor_first z) w A f
  obtain ⟨ι,r,temp⟩ := signed_cut z sz b bank
  exact ⟨z,sz,n,n',bank,ι,r,(temp _).mpr tr⟩

end IU13B2.Dyadic.InternalTree.Loom
