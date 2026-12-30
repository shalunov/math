import B2OriginalWindow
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

structure comparisonPacket (M : Presentation O) (R γ T U π d K L B β X Z : V.obj)
    (J : V.obj → Prop) : Prop where
  trees : uniformSigns M R γ T U π d K L
  first : markedSection V π d K
  second : markedSection V π d L
  pre : nameComparison M π d K L B β X J
  zone : forcingZone M γ T U X Z
  ground : ∀ x y, levelTree V γ (sectionLevels V T x y) ∧ levelTree V γ (sectionLevels V U x y)
  images : ∀ {N : ZFCModel.{0}} (i : Inclusion V N) x y,
    levelTree N (i.j γ) (sectionLevels N (i.j T) x y) ∧ levelTree N (i.j γ) (sectionLevels N (i.j U) x y)

theorem originalSign.packet (h : originalSign V R) (t : allLiteralTails V) (M : Presentation O) :
    ∃ γ T U π d K L B β X Z J, comparisonPacket M R γ T U π d K L B β X Z J := by
  obtain ⟨κ,_,s,a⟩ := uniform_rank_height M
  obtain ⟨γ,T,U,c,f,e⟩ := h.trees_at_levels s
  obtain ⟨w,π,F,d,H,A,D,K,L,j,v,m,l,_,b,p,z,r⟩ := c
  obtain ⟨B,β,X,J,y⟩ := t.before_filter M π d K L
  obtain ⟨Z,q⟩ := forcingZone.obtain M γ T U X
  refine ⟨γ,T,U,π,d,K,L,B,β,X,Z,J,⟨w,j,z.original v m l,r.original v m l,?_⟩,?_,?_,y,q,f,e⟩
  · intro S g
    exact ⟨fun _ _ x₀ y₀ => z.new_pairs (checkInclusion M g) j v m l b p (a g) x₀ y₀,
      fun _ _ x₀ y₀ => r.new_pairs (checkInclusion M g) j v m l b p (a g) x₀ y₀⟩
  · obtain ⟨_,_,_,_,st⟩ := z
    exact ⟨j,F,_,_,v,m,l,st⟩
  obtain ⟨_,_,_,_,st⟩ := r
  exact ⟨j,F,_,_,v,m,l,st⟩

end IU13B2.Dyadic.InternalTree.Loom
