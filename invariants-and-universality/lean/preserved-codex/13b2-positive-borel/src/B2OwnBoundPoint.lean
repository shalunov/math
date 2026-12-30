import B2OwnBoundRun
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

def deskPoint (V : ZFCModel.{0}) (z a n x y : V.obj) :=
  ∃ b v, a = V.ordered b v ∧
    ∃ X j θ g R u w t, b = V.ordered X u ∧ u = V.ordered j w ∧
      w = V.ordered θ t ∧ t = V.ordered g R ∧
      ∃ i k l h M₁ J₁, g = V.ordered z i ∧ i = V.ordered n k ∧
        k = V.ordered x l ∧ l = V.ordered y h ∧ h = V.ordered M₁ J₁

theorem deskPoint.definable (V : ZFCModel.{0}) (z a n x y : Nat) :
    V.D (fun s => deskPoint V (s z) (s a) (s n) (s x) (s y)) := by
  unfold deskPoint
  sets16410

theorem deskPoint.head (s : turnState V) (v : V.obj) :
    deskPoint V V.empty (V.ordered s.code v) s.n s.x s.y :=
  ⟨_,_,rfl,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩

theorem deskPoint.only (h : deskPoint V V.empty (V.ordered s₂.code v) n x y) :
    s₂.n = n ∧ s₂.x = x ∧ s₂.y = y := by
  obtain ⟨b,_,e,X,j,θ,g,R,u,w,t,rfl,rfl,rfl,rfl,i,k,l,h,M₁,J₁,rfl,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,_,d,_⟩ := historyRow.inj (B₂:=X) (k₂:=j) (g₂:=θ)
    (W₂:=boardPoint V V.empty n x y M₁ J₁) (θ:=R) (ordered_inj e).1
  obtain ⟨_,a,b,c,_⟩ := boardPoint.inj d
  exact ⟨a,b,c⟩

end IU13B2.Dyadic.InternalTree.Loom
