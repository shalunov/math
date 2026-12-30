import B2OwnFormulaRoute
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

def deskWord (V : ZFCModel.{0}) (B k X ξ K j m l u v g : V.obj) :=
  ∃ X' ξ' K' j' a b c d, V.atPair k X X' ∧ V.atPair k ξ ξ' ∧ V.atPair k K K' ∧ V.atPair k j j' ∧
    V.mem g B ∧ V.Map g l ξ' ∧ a = V.ordered v g ∧ b = V.ordered u a ∧ c = V.ordered l b ∧
    V.mem c X' ∧ d = V.ordered g m ∧ V.atPair K' d j'

theorem deskWord.form (V : ZFCModel.{0}) (b k x d i j m l u v g : Nat) :
    V.D (fun s => deskWord V (s b) (s k) (s x) (s d) (s i) (s j) (s m) (s l) (s u) (s v) (s g)) := by
  unfold deskWord
  sets16410

theorem deskWord.read (r : arenaSetup a₂ D i J K F A f) (h : V.Map k D B) :
    deskWord V B k a₂.X ξ a₂.K a₂.j m ℓ u v Z ↔
    oddWord V B (V.app k a₂.X) (V.app k ξ) (V.app k a₂.K) (V.app k a₂.j) m ℓ u v Z := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,x,y,z,w,g,n,rfl,rfl,rfl,c,rfl,d⟩
    rw [map_at h x,map_at h y,map_at h z,map_at h w]
    exact ⟨g,n,c,d⟩
  rintro ⟨g,n,c,d⟩
  exact ⟨_,_,_,_,_,_,_,_,(h.2 _ r.data.x).2,(h.2 _ r.data.y).2,
    (h.2 _ r.data.tags).2,(h.2 _ r.data.j).2,g,n,rfl,rfl,rfl,c,rfl,d⟩

end IU13B2.Dyadic.InternalTree.Loom
