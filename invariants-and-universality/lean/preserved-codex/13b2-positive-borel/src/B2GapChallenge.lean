import B2SearchPacket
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

def stampedRun (V : ZFCModel.{0}) (I : V.obj → Prop) (d K a b : V.obj) :=
  V.Map b V.omega V.omega ∧ ∀ n, V.mem n V.omega →
    ∃ s i m u, I s ∧ I i ∧ I m ∧ I u ∧ V.Map s n V.omega ∧ V.sub s b ∧ V.atPair d s i ∧
      V.mem i V.omega ∧ V.mem m V.omega ∧ takeBits V a m u ∧ rowStamp V K i m u

def refuteSign (V : ZFCModel.{0}) (I : V.obj → Prop) (π d K x y : V.obj) :=
  ∀ a, I a → real V a → rawInputs V π x y a → ∃ b, I b ∧ stampedRun V I d K a b

variable {I₀ : V.obj → Prop}

theorem seesSearch.index (h : seesSearch V I₀ π d K L) (s : V.mem n V.omega) : I₀ n :=
  h.2.2.2.2.2.1 n ((V.laws.power_spec _ _).mpr (V.omega_ord.1 _ s))

theorem stampedRun.exact {K' : V.obj} (h : seesSearch V I₀ π d K L)
    (o : observes V K' a X) :
    (∃ b, I₀ b ∧ stampedRun V I₀ d K' a b) ↔ branch V V.omega d X := by
  constructor
  · rintro ⟨b,_,m,t⟩
    refine ⟨b,m,fun n r => ?_⟩
    obtain ⟨s,i,k,u,_,_,_,_,w,l,e,j,v,p,q⟩ := t _ r
    exact ⟨s,i,w,l,e,(o _).mpr ⟨j,k,u,v,p,q⟩⟩
  rintro ⟨b,m,t⟩
  have hm := h.2.2.2.2.2.2
  refine ⟨b,hm _ _ (fun _ z => z) m,m,fun n r => ?_⟩
  obtain ⟨s,i,w,l,e,j⟩ := t _ r
  obtain ⟨iw,k,u,v,p,q⟩ := (o _).mp j
  have ur : real V u := (V.laws.power_spec _ _).mpr
    fun _ z => V.omega_ord.1 _ v _ (p.asSub _ z)
  exact ⟨s,i,k,u,hm _ _ (V.omega_ord.1 _ r) w,h.index iw,h.index v,
    h.2.2.2.2.2.1 _ ur,w,l,e,iw,v,p,q⟩

theorem seesSearch.refutes {K' : V.obj} (h : seesSearch V I₀ π d K L) :
    refuteSign V I₀ π d K' x y ↔ ¬sectionSearch V π K' d x y := by
  constructor
  · rintro f ⟨a,X,m,t,o,l⟩
    exact l ((stampedRun.exact h o).mp (f _ (h.2.2.2.2.2.1 _ m) m t))
  intro k a _ m t
  obtain ⟨X,o⟩ := observe_set V K' a
  exact (stampedRun.exact h o).mpr (Classical.byContradiction fun l => k ⟨a,X,m,t,o,l⟩)

end IU13B2.Dyadic.InternalTree.Loom
