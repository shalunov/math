import B2OwnFormulaStep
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

def deskPin (V : ZFCModel.{0}) (o D X i δ κ ρ L : V.obj) :=
  V.isTrans X ∧ internalElementary V o D X i ∧ V.atPair i δ δ ∧
  (∀ z, V.Map z o X → V.mem z X) ∧ V.mem L X ∧ stageLevel V X ρ L ∧
  ∀ x, V.mem x κ → V.atPair i x x

theorem deskPin.form (V : ZFCModel.{0}) (o d x i a k r l : Nat) :
    V.D (fun s => deskPin V (s o) (s d) (s x) (s i) (s a) (s k) (s r) (s l)) := by
  unfold deskPin Sets.isTrans
  repeat' first | apply move_elementary | apply stageLevel.form | apply ZFCModel.D.atom | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.every

theorem deskPin.read (p : storedCut V D D i δ H κ ρ) :
    deskPin V V.omega D X j δ κ ρ (V.app H ρ) ↔ storedCut V D X j δ H κ ρ := by
  unfold deskPin
  rw [elementary_code]
  constructor
  · rintro ⟨t,e,d,z,u,h,g⟩
    have s := p.path
    exact ⟨⟨s.root,s.source,t,e,s.height,map_at e.1 d,s.levelsIn,s.segments,z⟩,
      p.large,p.small,p.below,u,h,fun x w => map_at e.1 (g x w)⟩
  intro h
  have v := h.path
  have d := (v.arrow.1.2 _ v.height).2
  rw [v.fixed] at d
  refine ⟨v.target,v.arrow,d,v.closed,h.level,h.exactLevel,?_⟩
  intro x w
  have c := v.source _ v.height _ h.small
  have a := (v.arrow.1.2 _ (v.source _ (v.source _ c _ h.below) _ w)).2
  rwa [h.fixed _ w] at a

end IU13B2.Dyadic.InternalTree.Loom
