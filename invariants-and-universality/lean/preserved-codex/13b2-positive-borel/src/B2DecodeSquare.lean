import B2DecodeObtain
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



def onSquare (V : ZFCModel.{0}) (a E : V.obj) :=
  ∀ z, V.mem z E → ∃ x, V.mem x a ∧ ∃ y, V.mem y a ∧ z = V.ordered x y

def stageSquare (V : ZFCModel.{0}) (X k A : V.obj) :=
  ∀ E, V.mem E X → onSquare V k E → V.mem E A

theorem stageSquare.ticket (V : ZFCModel.{0}) (k A : Nat) :
    relativeTicket V (fun X s => stageSquare V X (s k) (s A)) := by
  unfold stageSquare onSquare
  repeat' first | apply relativeTicket.each | apply relativeTicket.imp | apply relativeTicket.inside |
    apply relativeTicket.hit | apply relativeTicket.pair | apply relativeTicket.mem

theorem stageSquare.image (e : Elementary V X Y j) (x : V.isTrans X) (y : V.isTrans Y)
    (m : V.mem k X) (p : V.mem A X) :
    stageSquare V X k A ↔ stageSquare V Y (V.app j k) (V.app j A) :=
  (innerEmbedding.ofFull e x y).read (stageSquare.ticket V 0 1)
    (push k (V.env A)) (by rintro (_|_); exact m; exact p)

theorem stageSquare.rank (v : levels V θ H) (h : Inaccessible V θ)
    (m : V.mem k θ) (X : V.obj) : stageSquare V X k (V.app H θ) := by
  intro E _ r
  obtain ⟨B,b⟩ := V.cartesian k k
  have k₁ := v.ordinals h.1.1 (at_top _ _) _ m
  apply rank_subset_mem v (column_product h v k₁ k₁ b)
  intro z p
  obtain ⟨x,t,y,u,d⟩ := r _ p
  exact (b _).mpr ⟨_,_,t,u,d⟩

theorem onSquare.enlarge (h : onSquare V a E) (p : V.sub a b) :
    onSquare V b E := by
  intro z m
  obtain ⟨x,u,y,t,r⟩ := h _ m
  exact ⟨x,p _ u,y,p _ t,r⟩

theorem ordinalCode.square (h : ordinalCode V a E Y p) : onSquare V a E := by
  intro z m
  obtain ⟨x,y,u,v,d⟩ := h.2.2.1 _ m
  exact ⟨x,u,y,v,d⟩

end IU13B2.Dyadic.InternalTree.Loom
