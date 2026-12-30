import B2OwnFormulaLive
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

def deskSmall (V : ZFCModel.{0}) (D X n R : V.obj) :=
  V.AtMost X D ∧ ∀ p, V.mem p n → ∀ B k g t l a,
    V.atPair R p a → deskRow V B k g t l a → V.AtMost B D

theorem deskSmall.form (V : ZFCModel.{0}) (d x n r : Nat) :
    V.D (fun s => deskSmall V (s d) (s x) (s n) (s r)) := by
  unfold deskSmall
  repeat' first | apply deskRow.form | apply ZFCModel.D.atMost | apply ZFCModel.D.atom | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.every

def deskStateCode (V : ZFCModel.{0}) (z X j θ n x y M J R c : V.obj) :=
  ∃ a b, deskRow V n x y M J a ∧ b = V.ordered z a ∧ deskRow V X j θ b R c

theorem deskStateCode.form (V : ZFCModel.{0}) (z x j b n u v m h r c : Nat) :
    V.D (fun s => deskStateCode V (s z) (s x) (s j) (s b) (s n) (s u) (s v) (s m) (s h) (s r) (s c)) := by
  unfold deskStateCode
  repeat' first | apply deskRow.form | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem deskSmall.read (h : V.Map s₂.R s₂.n U) :
    deskSmall V D s₂.X s₂.n s₂.R ↔ s₂.small D := by
  unfold deskSmall turnState.small
  apply and_congr Iff.rfl
  constructor
  · intro u p w B k g t l e
    exact u _ w _ _ _ _ _ _ (h.2 _ w).2 (deskRow.read.mpr e)
  intro u p w B k g t l a v e
  exact u _ w _ _ _ _ _ ((map_at h v).trans (deskRow.read.mp e))

theorem deskStateCode.read :
    deskStateCode V V.empty X j θ n x y M₁ J₁ R c ↔
      c = (turnState.mk X j θ n x y M₁ J₁ R).code := by
  unfold deskStateCode
  simp only [deskRow.read]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  exact fun e => ⟨_,_,rfl,rfl,e⟩

end IU13B2.Dyadic.InternalTree.Loom
