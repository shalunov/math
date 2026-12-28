import RelayReflection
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



theorem actual_packet_reflection [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (c : Count V S)
    (ζ : Formula) (Γ τ : V.obj) (fs l : List Formula) (params : List V.obj) :
    ∃ k χ H A U f D b π d r v X Y Z,
      Universe V k χ H ∧ V.Product U U D ∧
      Setup M H A U f S b π τ d r v X Y Z (ownDense :: fs) ∧
      selectedChecks V P L H A U f (ownDense :: fs) (packetRequests ++ l) ∧
      Rise.Ready V P L A ∧ BitGuard V ζ P L Γ A ∧ candidateOrders V P L T D₀ A U f ∧
      V.mem V.omegaTwo A ∧ (∀ x ∈ params, V.mem x A) ∧
      (∀ E : ZFCModel.{0}, ∀ e : Inclusion V E, ∀ I B,
        LocalFilter V (V.app f P) (V.app f L) U I → Visible e B I →
        ∀ a Q R, Cross.Stage V P L T D₀ Q R a → V.mem a A →
          ∃ F, Visible e F (segment V I (V.app f Q)) ∧
            reflectsPackets E (readDomain e D F)) ∧
      ∀ p, V.mem p P → V.mem p A →
      ∃ q, V.atPair L q p ∧ Reading.Master V P L A q ∧
        (∃ G, Generic (internalOrder sys.iter.orderOn) G ∧ q ∈ G) ∧
        ∀ G, ∀ g : Generic (internalOrder sys.iter.orderOn) G, q ∈ G →
          let J := ownFilter V A f G
          let e := checkInclusion M g
          V.app f p ∈ J ∧ LocalFilter V (V.app f P) (V.app f L) U J ∧
          (∃ B, Visible e B J) ∧ ∀ a Q R, Cross.Stage V P L T D₀ Q R a → V.mem a A →
            ∃ F, Visible e F (segment V J (V.app f Q)) ∧
              reflectsPackets (extension M g) (readDomain e D F) := by
  obtain ⟨B,t⟩ := tower_pool V P 8
  obtain ⟨k,χ,H,A,U,f,D,b,π,d,r,v,X,Y,Z,h,u,o,s,w,y,z,n,p,j⟩ :=
    actual_prefixes sys M c ζ Γ τ fs (packetRequests ++ l) (B :: params)
  have m := s.1.c.hull.inside B (p _ List.mem_cons_self)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,u,o,s,w,y,z,n,
    fun x i => p _ (List.mem_cons_of_mem B i),
    fun _ _ _ _ i a _ _ _ st l => simultaneous_packets w s h u t m i a st l,?_⟩
  intro p i a
  obtain ⟨q,b₀,c₀,g₀,v⟩ := j _ i a
  refine ⟨_,b₀,c₀,g₀,?_⟩
  intro G g q₀
  obtain ⟨x,l,⟨F,F₀⟩,_⟩ := v G g q₀
  exact ⟨x,l,⟨F,F₀⟩,fun _ _ _ st l' => simultaneous_packets w s h u t m l F₀ st l'⟩

end IU13B2.Dyadic.InternalTree.Loom
