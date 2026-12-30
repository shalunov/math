import B2RankAddresses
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

def spelled (V : ZFCModel.{0}) (f z w : V.obj) :=
  ∀ i j r k, V.atPair f i (V.ordered j r) → V.atPair z r k → V.atPair w i (V.ordered j k)

theorem rankSpelling (o : V.Ordinal κ) (s₁ : V.sub χ κ)
    (c : V.Product V.omega χ ξ) (h : V.mem n V.omega) (l : V.Map w n ξ) :
    ∃ m z F f, V.mem m V.omega ∧ risingTuple V m χ z ∧ V.Product V.omega m F ∧
      V.Map f n F ∧ spelled V f z w := by
  obtain ⟨R,t⟩ := V.relate n χ (V.env w)
    (fun s => ∃ j a, V.atPair (s 2) (s 0) a ∧ a = V.ordered j (s 1)) (by int16410)
  change V.Rel n χ R (fun i x => ∃ j a, V.atPair w i a ∧ a = V.ordered j x) at t
  obtain ⟨g,r,e⟩ := select t (fun i q => by
    obtain ⟨j,x,_,v,d⟩ := (c _).mp (l.2 _ q).1
    exact ⟨x,v,j,_,(l.2 _ q).2,d⟩)
  obtain ⟨X,a,b,u⟩ := coloredRange r
  obtain ⟨m,z,v,⟨zm,d⟩,onto⟩ := ordinalAddresses o (fun _ k => s₁ _ (a _ k))
    (Fragment.size_of_range b u) h
  obtain ⟨F,p⟩ := V.cartesian V.omega m
  obtain ⟨Q,s₂⟩ := V.relate n F (push w (V.env z))
    (fun s => ∃ j r k a, s 1 = V.ordered j r ∧ V.atPair (s 3) r k ∧
      V.atPair (s 2) (s 0) a ∧ a = V.ordered j k) (by int16410)
  change V.Rel n F Q (fun i x => ∃ j r k a, x = V.ordered j r ∧ V.atPair z r k ∧
    V.atPair w i a ∧ a = V.ordered j k) at s₂
  obtain ⟨f,fm,t₀⟩ := select s₂ (fun i k => by
    obtain ⟨j,_,e₀,rfl⟩ := e _ k
    obtain ⟨q,r₀,u₀⟩ := onto _ (b.2 _ k).1
    have j₀ := ((product_entry c _ _).mp (pair_domain l e₀).2).1
    exact ⟨_,(product_entry p _ _).mpr ⟨j₀,r₀⟩,j,q,_,_,rfl,u₀ ▸ (zm.2 _ r₀).2,e₀,rfl⟩)
  refine ⟨m,z,F,f,v,⟨⟨zm.1,fun i q => ⟨a _ (zm.2 _ q).1,(zm.2 _ q).2⟩⟩,d⟩,p,fm,?_⟩
  intro i j r' k h₀ h₁
  obtain ⟨_,_,_,_,e₁,e₂,o₀,rfl⟩ := t₀ _ (pair_domain fm h₀).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((map_at fm h₀).symm.trans e₁)
  rw [← map_at zm h₁,map_at zm e₂]
  exact o₀

end IU13B2.Dyadic.InternalTree.Loom
