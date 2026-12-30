import B2OwnFormulaSmall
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

def deskValid (V : ZFCModel.{0}) (o z D δ κ ρ H L i W Z P J d Q b : V.obj) :=
  ∃ X j θ n x y M₁ J₁ R c v,
    deskStateCode V z X j θ n x y M₁ J₁ R c ∧ b = V.ordered c v ∧
    deskLive V o z D δ κ ρ H L i W Z P J d X j θ n x y M₁ J₁ R ∧
    deskSmall V D X n R ∧ V.mem R Q ∧ V.mem v Q

theorem deskValid.form (V : ZFCModel.{0}) (o z d a k r h l i p q u j y v b : Nat) :
    V.D (fun s => deskValid V (s o) (s z) (s d) (s a) (s k) (s r) (s h) (s l) (s i) (s p) (s q) (s u) (s j) (s y) (s v) (s b)) := by
  unfold deskValid
  repeat' first | apply deskStateCode.form | apply deskLive.form | apply deskSmall.form | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem deskValid.read (r : arenaSetup a₂ D i J K F A f) :
    deskValid V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.L a₂.j a₂.W₁ a₂.Z₁ (V.app a₀.H δ) J a₂.d Z b ↔
    turnDesk a₂ D J Z b := by
  unfold deskValid
  simp only [deskStateCode.read,deskLive.read r]
  constructor
  · rintro ⟨X,j,θ,n,x,y,M₁,J₁,R,_,v,rfl,e,h,k,z,t⟩
    obtain ⟨U,m⟩ := h.rows
    let s : turnState V := ⟨X,j,θ,n,x,y,M₁,J₁,R⟩
    exact ⟨s,v,⟨h,(deskSmall.read (s₂:=s) m).mp k,z⟩,t,e⟩
  rintro ⟨s,v,⟨a,c,z⟩,k,e⟩
  obtain ⟨_,m⟩ := pathNow.rows a
  exact ⟨s.X,s.j,s.θ,s.n,s.x,s.y,s.M,s.J,s.R,_,v,rfl,e,a,(deskSmall.read m).mpr c,z,k⟩

end IU13B2.Dyadic.InternalTree.Loom
