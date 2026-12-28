import RelayInternalDenial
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem actual_gap (M : Presentation O) (g : Generic O G)
    (θ : SilverLanguage.Formula (Fin 2)) (good : silverHolds V (silverEvery θ))
    (h : failsAt M g θ τ) :
    ∃ p ∈ G, ∃ α β₀ D s,
      signedGround M θ τ p α β₀ D s ∧
      (∀ l forms, ∀ S, Count V S → ∀ params : List V.obj, ∃ X A U f B Y I,
        MarkedGap M θ l forms X A U f B Y I τ p α β₀ D s ∧
        forcingPair V U Y (V.app f M.carrier) (V.app f M.edges) B ∧
        V.sub S A ∧ ∀ z ∈ params, V.mem z A) := by
  obtain ⟨p,j,d⟩ := voted_denial M g θ h
  obtain ⟨α,Ξ,R,β₀,v,D,T,N,k⟩ := encode_root V (bundle V M.carrier M.edges τ p)
  obtain ⟨s,t⟩ := (silver_every _ _).mp good D
  have i : signedGround M θ τ p α β₀ D s :=
    ⟨k.addresses.square.1,k.addresses.ord,k.bounded,t,_,_,_,_,_,_,k⟩
  refine ⟨p,j,α,β₀,D,s,i,?_⟩
  intro l forms S m params
  obtain ⟨W,n⟩ := generic_label V M.carrier
  let L := sharpRequests V θ l
  obtain ⟨X,A,U,f,B,Y,I,b,j₀,z,y⟩ := sample_extension M (requestNames V L)
    (silverReversed θ :: forms) (g.valid _ j) m
    (W :: α :: Ξ :: R :: β₀ :: v :: D :: T :: N :: s :: τ :: params)
  have e : SampleExtension M L (silverReversed θ :: forms) X A U f B Y I := by
    refine ⟨⟨b.hull.transitive,b.hull.c,?_⟩,b.elect,b.visible,b.order,b.generic,b.domain,
      b.transitive,b.old,b.omega,b.small,b.truth⟩
    intro φ u
    apply b.hull.honest
    rcases List.mem_cons.mp u with rfl|q
    · exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr q))
  have a := y τ (by simp)
  refine ⟨X,A,U,f,B,Y,I,⟨e,a,g.valid _ j,j₀,i,?_,(e.hull.sentence _ (by
    simp [L,sharpRequests])).mpr good,e.gap θ a j₀ d,fun {_} k u => denial_vote M k θ u d⟩,
    b.pair (y _ (by simp)) n,z,fun _ u => y _ (by simp [u])⟩
  apply small_bundle e.hull b.names.1 θ (by simp [L,sharpRequests]) _ _ _ _ _ _ _ _ _
    e.elect.hasP e.elect.hasL a (e.elect.localF.inside _ j₀).1 k t
  all_goals apply y; simp

end IU13B2.Dyadic.InternalTree.Loom
