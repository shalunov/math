import RelayRecordImage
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

def observerAgreement (V : ZFCModel.{0}) (f a B A : V.obj) :=
  ∀ i k, V.mem i a → V.atPair f i k → ∀ y, observedAt V B k y ↔ observedAt V A k y

theorem followsTo.truncate (m : followsTo V X B f F j) (o : V.Ordinal a) (d : V.sub a j)
    (c : Cut V X a Y) (l : Cut V F a H) (r : observerAgreement V f a B A) :
    followsTo V Y A f H a := by
  intro p k v
  rw [l,and_iff_left v,m _ ((c _).mp k).1 (fun _ t => d _ (v _ t))]
  have eq (x) (i : V.mem x a) : agreesTo V F H x := by
    intro u b
    exact ((l _).trans (and_iff_left (fun _ q => o.1 _ i _ (b _ q)))).symm
  refine (tracks_local v eq).trans ?_
  unfold tracks
  refine forall_congr' fun x => forall_congr' fun w => forall_congr' fun z =>
    imp_congr_right fun i => imp_congr_right fun s => exists_congr fun y =>
      and_congr_right fun _ => ?_
  exact r _ _ (v _ ⟨w,i⟩) s y

theorem record_truncate (o : V.Ordinal a) (a₀ : V.Ordinal j) (d : V.sub a j)
    (c : Cut V X a Y) (r : observerAgreement V f a B A) (l : early V p a) :
    recorded V X B f j p ↔ recorded V Y A f a p := by
  obtain ⟨F,u,m⟩ := ledger a₀ X B f
  obtain ⟨H,k⟩ := cut_exists V F a
  have v : V.sub H Y := by
    intro x i
    obtain ⟨h,t⟩ := (k _).mp i
    exact (c _).mpr ⟨u _ h,t⟩
  rw [recorded_iff a₀ u m (fun _ h => d _ (l _ h)),recorded_iff o v
    (m.truncate o d c k r) l,k,and_iff_left l]

theorem observed_cut (h : Cut V F a H) (o : V.Ordinal a) (i₀ : V.mem i a)
    (k : ∀ p v, V.mem p F → V.atPair p i v → ∃ q, V.mem q H ∧ V.atPair q i v) :
    observedAt V F i y ↔ observedAt V H i y := by
  have eq : agreesTo V F H i := fun _ u =>
    ((h _).trans (and_iff_left (fun _ q => o.1 _ i₀ _ (u _ q)))).symm
  constructor
  · rintro ⟨p,v,l,t,w⟩
    obtain ⟨q,u,b⟩ := k _ _ l t
    exact ⟨q,v,u,b,eq.read.mp w⟩
  rintro ⟨p,v,l,t,w⟩
  exact ⟨p,v,((h _).mp l).1,t,eq.read.mpr w⟩

end IU13B2.Dyadic.InternalTree.Loom
