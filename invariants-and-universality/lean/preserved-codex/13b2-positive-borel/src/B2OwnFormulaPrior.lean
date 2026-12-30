import B2OwnFormulaRows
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

def deskPrior (V : ZFCModel.{0}) (o D X δ κ ρ H L j W Z θ n M₁ J₁ R : V.obj) :=
  ∀ p, V.mem p n → ∃ B k g w l μ Y a b c,
    V.atPair R p a ∧ deskRow V B k g w l a ∧ V.mem l o ∧ V.atPair M₁ p b ∧ deskTag V b l ∧
    V.atPair J₁ p c ∧ c = V.ordered μ Y ∧ deskHeld V o D X δ κ ρ H L j W Z θ B k g μ Y w

theorem deskPrior.form (V : ZFCModel.{0}) (o d x a k r h l j p q t n m u e : Nat) :
    V.D (fun s => deskPrior V (s o) (s d) (s x) (s a) (s k) (s r) (s h) (s l) (s j) (s p) (s q) (s t) (s n) (s m) (s u) (s e)) := by
  unfold deskPrior
  repeat' first | apply deskHeld.form | apply deskTag.form | apply deskRow.form | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every

theorem deskPrior.read (r : arenaSetup a₂ D i J K F A f)
    (m : V.Map M₁ n U) (v : V.Map J₁ n U) (z : V.Map R n T) :
    deskPrior V V.omega D X δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ)
      a₂.L a₂.j a₂.W₁ a₂.Z₁ θ n M₁ J₁ R ↔ oldReplies a₂ D X θ n M₁ J₁ R := by
  unfold deskPrior
  simp only [deskRow.read,deskTag.read,deskHeld.read r]
  constructor
  · intro h p t
    obtain ⟨B,k,g,w,l,μ,Y,_,_,_,u,q,o,d,e,c,a,b⟩ := h _ t
    rw [←map_at z u] at q
    rw [←map_at m d] at e
    rw [←map_at v c] at a
    exact ⟨_,_,_,_,_,_,_,q,o,e,a,b⟩
  intro h p t
  obtain ⟨B,k,g,w,l,μ,Y,u,q,o,d,e⟩ := h _ t
  exact ⟨_,_,_,_,_,_,_,_,_,_,(z.2 _ t).2,u,q,(m.2 _ t).2,o,(v.2 _ t).2,d,e⟩

end IU13B2.Dyadic.InternalTree.Loom
