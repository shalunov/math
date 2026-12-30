import B2FullNameBound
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

structure searchPacket (M : Presentation O) (π d K L B β T : V.obj) : Prop where
  mark : ∃ α X Y f u τ ρ ξ, markedPacket M α X Y β f B T u τ ρ ξ
  allNames : ∀ {S : Set V.obj} (g : Generic O S),
    seesSearch (extension M g) (packetValue M g T)
      (check M g π) (check M g d) (check M g K) (check M g L)

theorem searchPacket.obtain (M : Presentation O) (π d K L : V.obj) :
    ∃ B β T, searchPacket M π d K L B β T := by
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨τ,a⟩ := allSubnames.obtain M V.omega
  obtain ⟨ρ,b⟩ := allSubnames.obtain M P
  obtain ⟨ξ,e⟩ := labels_total V M.carrier (searchParameters V π d K L)
  obtain ⟨α,X,Y,β,f,B,T,u,h⟩ := encode_root V (sharpForcingPacket M τ ρ ξ)
  have t : markedPacket M α X Y β f B T u τ ρ ξ := h
  obtain ⟨_,_,r,s,l⟩ := t.fields
  refine ⟨B,β,T,⟨α,X,Y,f,u,τ,ρ,ξ,t⟩,fun {_} g => ?_⟩
  let E := extension M g
  let ι := checkInclusion M g
  have v : packetValue M g T (ι.j (searchParameters V π d K L)) :=
    ⟨ξ,l,(check_eq M g e).symm⟩
  unfold searchParameters at v
  simp only [ι.pair,ι.natural] at v
  obtain ⟨nw,v₁⟩ := v.pair h.trans
  obtain ⟨nw₁,v₂⟩ := v₁.pair h.trans
  obtain ⟨nw₂,v₃⟩ := v₂.pair h.trans
  obtain ⟨l₁,l₂⟩ := v₃.pair h.trans
  refine ⟨nw,nw₁,nw₂,l₁,l₂,?_,?_⟩
  · intro x m
    have j := (E.laws.power_spec _ _).mp m
    rw [← ι.natural] at j
    obtain ⟨k,d₁,c⟩ := a g _ j
    exact ⟨k,h.trans _ r _ d₁,c⟩
  intro x n sub m
  have u₀ : E.sub x (ι.j P) := by
    intro z q
    obtain ⟨i,k,rfl⟩ := m.1 _ q
    have c := lift_product ι p
    rw [ι.natural] at c
    exact (product_entry c _ _).mpr ⟨sub _ k,(m.2 _ k).1⟩
  obtain ⟨k,d₁,c⟩ := b g _ u₀
  exact ⟨k,h.trans _ s _ d₁,c⟩

end IU13B2.Dyadic.InternalTree.Loom
