import B2ReturnCover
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


theorem descentBook.activeMount
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (m₀ : returnMark a₀ Q m κ μ Y Z F)
    (r : localMove V δ a₀.H Z κ ℓ θ R Y' j' (V.app a₀.H η))
    (absent : ¬V.atPair Q m (V.ordered μ Y))
    (b : V.mem (V.ordered μ Y) (V.app a₀.H η))
    (s : V.mem η ℓ) (w : V.mem μ η) (k : V.mem κ μ) :
    shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H η) ℓ R Y' j' (V.app a₀.H η) r ∧
      ∀ C, earlierWidths V δ κ C → V.mem μ (V.app j' C) := by
  have g := r.issuer
  have o := g.h.1.1
  have a := o.1 _ g.ellδ _ s
  have y := (ord_mem o g.ellδ).1 _ s _ w
  have v := a₀.levelsOk
  have z := v.ordinals o (below_top a) _ ((ord_mem o a).1 _ w _ k)
  obtain ⟨_,_,mark,_⟩ := m₀.stage
  obtain ⟨P,U,i,p,f,u,e,t,b₀⟩ := m₀.bank
  have small : V.sub U (V.app a₀.H δ) := fun _ q => p _ ((f _).mp q).1
  have code := v.mono o (below_top g.ellδ) s _ b
  have hit := h.shift g mark.small small u e m₀.tag b₀ y code t
  obtain ⟨π,el,d,c⟩ := r.root
  have y' := (r.jumps z).2.1 _ y
  exact ⟨⟨z,absent,hit,y,y',code,r,y',π,el,d,(c a₀.emb).1⟩,
    fun _ l => f.read g mark.small p u e y code t l⟩

end IU13B2.Dyadic.InternalTree.Loom
