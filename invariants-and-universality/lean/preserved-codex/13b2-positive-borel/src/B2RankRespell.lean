import B2RankSpelling
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

theorem spelled.make (m₀ : V.Map f n F) (c : V.Product V.omega m F) (a : V.Map z m χ)
    (q : V.Product V.omega χ ξ) : ∃ w, V.Map w n ξ ∧ spelled V f z w := by
  obtain ⟨Q,s₁⟩ := V.relate n ξ (push f (V.env z))
    (fun s => ∃ j r k u, s 1 = V.ordered j k ∧ V.atPair (s 3) r k ∧
      V.atPair (s 2) (s 0) u ∧ u = V.ordered j r) (by int16410)
  change V.Rel n ξ Q (fun i x => ∃ j r k u, x = V.ordered j k ∧ V.atPair z r k ∧
    V.atPair f i u ∧ u = V.ordered j r) at s₁
  obtain ⟨w,d,t⟩ := select s₁ (fun i e => by
    obtain ⟨j,r,g,h,l⟩ := (c _).mp (m₀.2 _ e).1
    exact ⟨_,(product_entry q _ _).mpr ⟨g,(a.2 _ h).1⟩,j,r,_,_,rfl,
      (a.2 _ h).2,(m₀.2 _ e).2,l⟩)
  refine ⟨w,d,?_⟩
  intro i j r k h₀ h₁
  have b := (pair_domain m₀ h₀).1
  obtain ⟨_,_,_,_,u₀,u₁,u₂,rfl⟩ := t _ b
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((map_at m₀ h₀).symm.trans (map_at m₀ u₂))
  rw [← map_at a h₁,map_at a u₁,← u₀]
  exact (d.2 _ b).2

theorem longStrip.firstBlock (l : longStrip V χ κ) :
    ∃ X, V.sub X χ ∧ Count V X ∧ ∀ m, V.mem m V.omega → ∃ t, risingTuple V m X t := by
  obtain ⟨_,σ,h,z⟩ := l
  have u := V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1
  obtain ⟨f,d,k⟩ := restrict_map h u
  obtain ⟨X,a,b,c⟩ := coloredRange d
  refine ⟨X,a,Fragment.size_of_range b c,?_⟩
  intro m q
  have sub := V.omega_ord.1 _ q
  obtain ⟨t,v,w⟩ := restrict_map b sub
  have eq (i) (s₁ : V.mem i m) : V.app t i = V.app σ i :=
    (map_at h (show V.atPair σ i (V.app t i) from k _ (w _ (v.2 _ s₁).2))).symm
  refine ⟨t,v,?_⟩
  intro i j f₀ g₁ r
  rw [eq _ f₀,eq _ g₁]
  exact z _ _ (u _ (sub _ f₀)) (u _ (sub _ g₁)) r

end IU13B2.Dyadic.InternalTree.Loom
