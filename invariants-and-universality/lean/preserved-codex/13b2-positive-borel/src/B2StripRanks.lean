import B2StripTree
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

def longStrip (V : ZFCModel.{0}) (β κ : V.obj) :=
  V.sub β κ ∧ ∃ σ, V.Map σ V.omegaOne β ∧
    ∀ i j, V.mem i V.omegaOne → V.mem j V.omegaOne → V.mem i j →
      V.mem (V.app σ i) (V.app σ j)

theorem longStrip.ranks (t : longStrip V β κ) (h : rankSystem V π F d J K)
    (s₁ : sectionSearch V π K d x y) : rankReads V π K J β x y := by
  obtain ⟨_,σ,m,e⟩ := t
  obtain ⟨a,X,f,u,j,o,v,r⟩ := (h.search (κ := V.omegaOne) (fun _ c => c)).mp s₁
  obtain ⟨R,k⟩ := V.relate V.omega β (push f (V.env σ))
    (fun s => ∃ z, V.atPair (s 2) (s 0) z ∧ V.atPair (s 3) z (s 1)) (by int16410)
  change V.Rel V.omega β R (fun i y => ∃ z, V.atPair f i z ∧ V.atPair σ z y) at k
  obtain ⟨g,w,z⟩ := select k (fun i c => by
    obtain ⟨l,b₀⟩ := v.2 _ c
    obtain ⟨p₀,q⟩ := m.2 _ l
    exact ⟨_,p₀,_,b₀,q⟩)
  have eq (i) (c : V.mem i V.omega) : V.app g i = V.app σ (V.app f i) := by
    obtain ⟨_,a₀,b₀⟩ := z _ c
    rw [map_at v a₀,map_at m b₀]
  refine ⟨a,X,g,u,j,o,w,?_⟩
  intro i i' t₁ t₂ p₁
  have sub := (V.laws.power_spec _ _).mp o.real
  rw [eq _ (sub _ t₁),eq _ (sub _ t₂)]
  exact e _ _ (v.2 _ (sub _ t₂)).1 (v.2 _ (sub _ t₁)).1 (r _ _ t₁ t₂ p₁)

def sameObjects (V : ZFCModel.{0}) : Inclusion V V where
  j x := x
  inj _ _ e := e
  members _a t := ⟨fun h => ⟨t,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩

structure fullSystem (V : ZFCModel.{0}) (π F d J K : V.obj) : Prop where
  base : rankSystem V π F d J K
  images : ∀ {N : ZFCModel.{0}} (ι : Inclusion V N),
    rankSystem N (ι.j π) (ι.j F) (ι.j d) (ι.j J) (ι.j K)

theorem markedSection.full (h : markedSection V π d K) :
    ∃ F J, fullSystem V π F d J K := by
  obtain ⟨F,J,l,v⟩ := h.system (sameObjects V)
  exact ⟨F,J,l,fun {_} ι => v ι⟩

theorem rankSystem.reject (h : rankSystem V π F d J K) (c : ¬sectionSearch V π K d x y) :
    ¬rankReads V π K J κ x y := by
  rintro ⟨a,X,f,b,t,j,m,r⟩
  exact c ⟨a,X,b,t,j,((h.2.2.2.2.1.ranks j.real).mp r).reject h.2.1 h.2.2.1 m⟩

end IU13B2.Dyadic.InternalTree.Loom
