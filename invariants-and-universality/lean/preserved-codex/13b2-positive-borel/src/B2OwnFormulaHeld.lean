import B2OwnFormulaLetter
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

def deskHeld (V : ZFCModel.{0}) (o D X δ κ ρ H L j W Z θ B i g μ Y w : V.obj) :=
  deskPin V o D B i δ κ ρ H ∧ deskOdd V o B i L j g μ Y W Z w ∧
    deskLarge V o w ∧ V.mem w δ ∧ V.mem ρ μ ∧ (∃ p, p = V.ordered μ Y ∧ V.mem p X) ∧
    sharedRank V B X w ∧ V.sub w θ

theorem deskHeld.form (V : ZFCModel.{0}) (o d x a k r h l j p q n b i g u y w : Nat) :
    V.D (fun s => deskHeld V (s o) (s d) (s x) (s a) (s k) (s r) (s h) (s l) (s j) (s p) (s q) (s n) (s b) (s i) (s g) (s u) (s y) (s w)) := by
  unfold deskHeld sharedRank
  repeat' first | apply deskPin.form | apply deskOdd.form | apply deskLarge.form | apply stageLevel.form | apply ZFCModel.D.atom | apply ZFCModel.D.sub | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem deskHeld.read (r : arenaSetup a₂ D i J K F A f) :
    deskHeld V V.omega D X δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.L a₂.j a₂.W₁ a₂.Z₁ θ B k u μ Y w ↔
      heldReply V D X δ a₀.H a₂.κ a₂.ρ a₂.L a₂.j a₂.W₁ a₂.Z₁ θ B k u μ Y w := by
  unfold deskHeld
  rw [deskPin.read r.pin,deskLarge.read]
  constructor
  · rintro ⟨p,l,h,b,q,⟨_,rfl,s⟩,m,t⟩
    exact ⟨p,(deskOdd.read p.path.arrow.1 r.data.rows r.data.j).mp l,h,b,q,s,m,t⟩
  intro h
  exact ⟨h.odd,(deskOdd.read h.odd.path.arrow.1 r.data.rows r.data.j).mpr h.line,
    h.large,h.below,h.low,⟨_,rfl,h.saved⟩,h.same,h.bound⟩

end IU13B2.Dyadic.InternalTree.Loom
