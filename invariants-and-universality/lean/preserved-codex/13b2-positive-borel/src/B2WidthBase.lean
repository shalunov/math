import B2WidthPolicy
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


def returnData.formed (s : returnData V) (Q A X k w T i W p : V.obj) :=
  s.edge Q A k w T i W p ∧ omegaRosterClosed V T ∧ omegaRosterClosed V s.B ∧
    s.base A k w ∧ (∀ z ∈ s.values w, V.mem z Q) ∧ V.mem A X

theorem widthSystem.cut (r : widthSystem V Q k ℓ)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (y : Inaccessible V σ) (w : levels V σ H') (x : X = V.app H' σ)
    (t : V.mem A Q) (t' : V.mem A X) (m : V.mem k η) (s' : V.mem ℓ σ)
    (q₀ : scaleCodes V Q) (g₀ : hasDiagonal V Q) :
    ∃ s : returnData V, ∃ T i W p, s.formed Q A X k ℓ T i W p := by
  subst A X
  obtain ⟨T,i,I,K,Z,P,E,F,W,q,c,ct,re,rf,cov,fix⟩ := r
  obtain ⟨B,f,L,g,d,cb⟩ := fix _ _ h v m t
  obtain ⟨_,b,u⟩ := c.owns.raise v h (c.trans _ t) m w y s'
  have br := d.bridge c h v rfl m b u re rf cov
  have l : lowCopy V (V.app H η) B f k ℓ I K Z P E F L g :=
    ⟨c.owns.less,ord_mem y.1.1 s',c.owns.labels,c.owns.tuples,br,d.classes,d.fixes,d.jump,d.span⟩
  exact ⟨⟨B,f,I,K,Z,P,E,F,L,g⟩,_,_,_,_,⟨c,d⟩,ct,cb,l,l.mounted h v rfl c.owns q₀ g₀ t,t'⟩

end IU13B2.Dyadic.InternalTree.Loom
