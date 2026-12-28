import RelayInternalGap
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

theorem internal_counterexample (M : Presentation O) (θ : SilverLanguage.Formula (Fin 2))
    (good : silverHolds V (silverEvery θ))
    (bad : ¬ supplies V (silverReversed θ) M.carrier M.edges)
    (l forms : List Formula) (m : Count V S) (params : List V.obj) :
    ∃ X A U f B Y G τ p α β₀ D s,
      MarkedGap M θ l forms X A U f B Y G τ p α β₀ D s ∧
        V.sub S A ∧ ∀ z ∈ params, V.mem z A := by
  obtain ⟨τ,p,v,d,j⟩ := missing_parameter M θ bad
  obtain ⟨α,X₀,R,β₀,g,D,T,N,k⟩ := encode_root V (bundle V M.carrier M.edges τ p)
  obtain ⟨s,t⟩ := (silver_every _ _).mp good D
  have i : signedGround M θ τ p α β₀ D s :=
    ⟨k.addresses.square.1,k.addresses.ord,k.bounded,t,_,_,_,_,_,_,k⟩
  obtain ⟨X,A,U,f,B,Y,G,h,b,z,y⟩ := sample_extension M (sharpRequests V θ l)
    (silverReversed θ :: forms) v m (α :: X₀ :: R :: β₀ :: g :: D :: T :: N :: s :: τ :: params)
  have a := y τ (by simp)
  have ways : bothWays V A := (needWays V).choose_spec A
    (fun _ u => h.hull.honest _ (by simp [sharpRequests,u]))
  refine ⟨X,A,U,f,B,Y,G,τ,p,α,β₀,D,s,⟨h,a,v,b,i,?_,
    (h.hull.sentence _ (by simp [sharpRequests])).mpr good,h.gap θ a b d,j⟩,z,
      fun _ u => y _ (by simp [u])⟩
  exact small_bundle h.hull ways θ (by simp [sharpRequests]) (y _ (by simp)) (y _ (by simp))
    (y _ (by simp)) (y _ (by simp)) (y _ (by simp)) (y _ (by simp)) (y _ (by simp))
    (y _ (by simp)) (y _ (by simp)) h.elect.hasP h.elect.hasL a
    (h.elect.localF.inside _ b).1 k t

theorem MarkedGap.refusal {θ : SilverLanguage.Formula (Fin 2)}
    (h : MarkedGap M θ l forms X A U f B Y G τ p α β₀ D s) :
    ¬ supplies V (silverReversed θ) M.carrier M.edges := by
  intro u
  have r := (h.sample.hull.refusal_at (φ := silverReversed θ) (by simp [sharpRequests]) h.sample.elect.hasL
    h.name (h.sample.elect.localF.inside _ h.start).1).mp h.gap.2.2.2.1
  obtain ⟨w,j⟩ := u τ p ((M.valid _).mpr h.valid)
  exact r w j

end IU13B2.Dyadic.InternalTree.Loom
