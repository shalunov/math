import B2OwnBoardGrow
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

def upToNow (V : ZFCModel.{0}) (n M₁ d μ : V.obj) :=
  ∀ i, V.mem i n → n = V.succ i → ∀ h, V.atPair M₁ i h →
    ∀ j, V.atPair d h j → V.mem j μ

def canIssue (V : ZFCModel.{0}) (δ o₀ S₁ S₂ d n x y M₁ J m : V.obj) :=
  legalLetter V δ o₀ S₁ S₂ x y M₁ J n m ∧
    ∃ μ, V.atPair d m μ ∧ upToNow V n M₁ d μ

def inkStep (V : ZFCModel.{0}) (n x x₁ : V.obj) :=
  MatchesWord V x x₁ n ∧ V.sub x₁ (V.succ n)

def boardAction (V : ZFCModel.{0}) (δ o₀ o₁ o₂ S₁ S₂ d Q s t : V.obj) :=
  (∃ n x y M₁ J m,
    s = boardPoint V o₀ n x y M₁ J ∧
    t = boardPoint V o₁ n x y (recordAdd V M₁ n m) J ∧
    canIssue V δ o₀ S₁ S₂ d n x y M₁ J m) ∨
  (∃ n x y M₁ J m r x₁,
    s = boardPoint V o₁ n x y M₁ J ∧
    t = boardPoint V o₂ n x₁ y M₁ (recordAdd V J n r) ∧
    V.atPair M₁ n m ∧ V.atPair Q m r ∧ inkStep V n x x₁) ∨
  ∃ n x y M₁ J y₁,
    s = boardPoint V o₂ n x y M₁ J ∧
    t = boardPoint V o₀ (V.succ n) x y₁ M₁ J ∧ inkStep V n y y₁

theorem upToNow.exact (h : V.Map M₁ n P) (w : V.Map d P δ) (nw : V.mem n V.omega) :
    upToNow V n M₁ d μ ↔
      ∀ i, V.mem i V.omega → n = V.succ i → V.mem (V.app d (V.app M₁ i)) μ := by
  constructor
  · intro r i _ s
    have a := h.2 i (s.symm ▸ at_top _ _)
    exact r _ (s.symm ▸ at_top _ _) s _ a.2 _ (w.2 _ a.1).2
  intro r i l s u v j t
  rw [←map_at w t,←map_at h v]
  exact r _ (V.omega_ord.1 _ nw _ l) s

end IU13B2.Dyadic.InternalTree.Loom
