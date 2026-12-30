import B2SearchInvariant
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

def allSubnames (M : Presentation O) (X B : V.obj) :=
  ∀ {S : Set V.obj} (g : Generic O S) (Y : (extension M g).obj),
    (extension M g).sub Y (check M g X) → ∃ τ, V.mem τ B ∧ g.name τ = Y

theorem allSubnames.obtain (M : Presentation O) (X : V.obj) : ∃ B, allSubnames M X B := by
  obtain ⟨a,h⟩ := labels_total V M.carrier X
  obtain ⟨F,p⟩ := V.cartesian (CohenRealization.BinaryNames.childBound V a) M.carrier
  refine ⟨V.power F,fun {_} g Y s => ?_⟩
  obtain ⟨n,t,q⟩ := subset_valued M g a F p (.mem 0 1) (fun _ => Y)
  rw [check_eq M g h] at s
  refine ⟨n,t,(extension M g).laws.ext _ _ (fun x => ?_)⟩
  exact (q _).trans ⟨And.right,fun e => ⟨s _ e,e⟩⟩

def seesSearch (V : ZFCModel.{0}) (I : V.obj → Prop) (π d K L : V.obj) :=
  I V.omega ∧ I π ∧ I d ∧ I K ∧ I L ∧
    (∀ a, real V a → I a) ∧ (∀ a n, V.sub n V.omega → V.Map a n V.omega → I a)

theorem seesSearch.mono {I J : V.obj → Prop} (s : seesSearch V I π d K L)
    (m : ∀ z, I z → J z) : seesSearch V J π d K L := by
  obtain ⟨a,b,c,t,k,x,y⟩ := s
  exact ⟨m _ a,m _ b,m _ c,m _ t,m _ k,fun _ h => m _ (x _ h),fun _ _ h l => m _ (y _ _ h l)⟩

def searchParameters (V : ZFCModel.{0}) (π d K L : V.obj) :=
  V.pair V.omega (V.pair π (V.pair d (V.pair K L)))

end IU13B2.Dyadic.InternalTree.Loom
