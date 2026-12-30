import B2OwnFormulaBoard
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

def deskLive (V : ZFCModel.{0})
    (o z D δ κ ρ H L i W Z P J d X j θ n x y M₁ J₁ R : V.obj) :=
  deskPin V o D X j δ κ ρ H ∧
    ∃ P₁ G₁ d₁ U, V.atPair j P P₁ ∧ V.atPair j J G₁ ∧ V.atPair j d d₁ ∧
      deskBoard V o z P₁ G₁ n x y M₁ J₁ ∧ deskLimit V o z ρ d₁ M₁ n θ ∧
      V.Map R n U ∧ deskPrior V o D X δ κ ρ H L i W Z θ n M₁ J₁ R

theorem deskLive.form (V : ZFCModel.{0}) (o z d a k r h l i p q u j y e t b n c g m s' v : Nat) :
    V.D (fun s => deskLive V (s o) (s z) (s d) (s a) (s k) (s r) (s h) (s l) (s i) (s p) (s q) (s u) (s j) (s y) (s e) (s t) (s b) (s n) (s c) (s g) (s m) (s s') (s v)) := by
  unfold deskLive
  repeat' first | apply deskPin.form | apply deskBoard.form | apply deskLimit.form | apply deskPrior.form | apply ZFCModel.D.graph | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem deskLive.read (r : arenaSetup a₂ D i J K F A f) :
    deskLive V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.L a₂.j a₂.W₁ a₂.Z₁
      (V.app a₀.H δ) J a₂.d X j θ n x y M₁ J₁ R ↔ pathNow a₂ D J X j θ n x y M₁ J₁ R := by
  unfold deskLive
  rw [deskPin.read r.pin]
  have length (p : storedCut V D X j δ a₀.H a₂.κ a₂.ρ) :=
    elementary_literal_map_image p.path.arrow p.path.source p.path.target
      r.plan.positions p.path.height r.lengths r.data.length.1
  constructor
  · rintro ⟨p,P₁,G₁,d₁,U,v,g,u,h,k,m,y⟩
    have a := p.path.arrow.1
    rw [←map_at a v,←map_at a g,deskBoard.read] at h
    rw [←map_at a u] at k
    exact ⟨p,h,(deskLimit.read h.issues (length p)).mp k,⟨_,m⟩,
      (deskPrior.read r h.issues h.answers m).mp y⟩
  intro h
  have m := h.cut.path.arrow.1
  obtain ⟨U,z⟩ := h.rows
  exact ⟨h.cut,_,_,_,_,(m.2 _ r.plan.positions).2,(m.2 _ r.plan.region).2,
    (m.2 _ r.lengths).2,deskBoard.read.mpr h.state,
    (deskLimit.read h.state.issues (length h.cut)).mpr h.last,z,
    (deskPrior.read r h.state.issues h.state.answers z).mpr h.prior⟩

end IU13B2.Dyadic.InternalTree.Loom
