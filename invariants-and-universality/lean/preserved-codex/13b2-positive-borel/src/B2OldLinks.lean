import B2HeightCharacter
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
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

theorem linkedAt.lift (ι : Inclusion V N₀) (e : linkedAt V V.omega γ T x y u v) :
    linkedAt N₀ N₀.omega (ι.j γ) (ι.j T) (ι.j x) (ι.j y) (ι.j u) (ι.j v) := by
  obtain ⟨i,j,⟨a,b,c⟩,⟨d,f,g⟩,r,z⟩ := linkedAt.level.mp e
  apply linkedAt.level.mpr
  refine ⟨ι.j i,ι.j j,⟨(rank_nat ι).mpr a,?_,lift_map ι c⟩,
    ⟨(rank_nat ι).mpr d,?_,lift_map ι g⟩,(ι.mem _ _).mpr r,old_subset ι z⟩
  · rw [levelImage ι T x y a]
    exact (ι.mem _ _).mpr b
  rw [levelImage ι T x y d]
  exact (ι.mem _ _).mpr f

theorem linkedAt.preimage (ι : Inclusion V N₀)
    (e : linkedAt N₀ N₀.omega (ι.j γ) (ι.j T) (ι.j x) (ι.j y) u' v') :
    ∃ u v, ι.j u = u' ∧ ι.j v = v' ∧ linkedAt V V.omega γ T x y u v := by
  obtain ⟨i,j,⟨a,b,c⟩,⟨d,f,g⟩,r,z⟩ := linkedAt.level.mp e
  obtain ⟨n,p,rfl⟩ := actual_inclusion_nat ι a
  obtain ⟨m,q,rfl⟩ := actual_inclusion_nat ι d
  obtain ⟨u,u₀,rfl⟩ := rank_old_map ι p c
  obtain ⟨v,v₀,rfl⟩ := rank_old_map ι q g
  rw [levelImage ι T x y p] at b
  rw [levelImage ι T x y q] at f
  exact ⟨u,v,rfl,rfl,linkedAt.level.mpr ⟨n,m,⟨p,(ι.mem _ _).mp b,u₀⟩,
    ⟨q,(ι.mem _ _).mp f,v₀⟩,(ι.mem _ _).mp r,fun _ w =>
      (ι.mem _ _).mp (z _ ((ι.mem _ _).mpr w))⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
