import B2SubtreeOwner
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem subtreeLow.owned (u : subtreeLow a₁)
    (e : Elementary V X Y i) (x : V.isTrans X) (b : V.isTrans Y)
    (v : levels V η W') (h : Inaccessible V η)
    (p : A = V.app W' η) (d : V.mem A X) :
    subtreeOwner V (V.app i A) (V.app i κ) (V.app i ℓ) (V.app i a₁.I) (V.app i a₁.K)
      (V.app i a₁.Z) (V.app i a₁.V₀) (V.app i a₁.E₁) (V.app i a₁.E₂) := by
  obtain ⟨r,g,t⟩ := fixedRestrict e x b d
  have a := u.transfer g (e.map_trans b d a₁.before) v h p
  rwa [t _ u.crit,t _ u.width,t _ u.labels,t _ u.tuples,t _ u.src,t _ u.dst,t _ u.unary,
    t _ u.binary] at a

theorem fixedSlice.moved (a : fixedSlice a₁ a₂)
    (e : Elementary V X Y i) (x : V.isTrans X) (y : V.isTrans Y)
    (h : innerGround V A) (ax : V.mem A X) (tx : V.mem a₁.T X)
    (p : V.mem a₁.f X) (q : V.mem a₂.f X) :
    Elementary V (V.app i Q) (V.app i a₂.T) (V.app i a₂.f) := by
  have v := a₂.step.1
  rw [a.target] at v ⊢
  exact subtreeImage e x y ax tx p a₁.step h a₁.after a.inside q v a.acts

theorem subtreeLow.movedSpan (u : subtreeLow a₁)
    (e : Elementary V X Y i) (x : V.isTrans X) (b : V.isTrans Y)
    (d : V.mem A X) (t : V.mem a₁.T X) (p : V.mem a₁.f X)
    (l : seedClosed V κ A) :
    NominalSpan V (V.app i A) (V.app i a₁.T) (V.app i a₁.f) (V.app i a₁.I) := by
  apply subtreeRead.shift e x b d t p (x _ d _ u.labels) a₁.step.1
  exact (a₁.issue.literalSpan a₁.before a₁.after a₁.step.1 l).2.2.1

end IU13B2.Dyadic.InternalTree.Loom
