import B2WidthLarge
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


variable {s₁ : returnData V}

theorem returnData.formed.compare (r : s₁.formed Q A X k ℓ T i W p)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (m : V.mem k η) (q₀ : V.mem A Q) (sc : scaleCodes V X) (e : Elementary V X Q π)
    (r' : s₁.edge X A k ℓ U j D q) :
    commonCode V X Q T U ℓ s₁.B s₁.L s₁.q := by
  subst A
  obtain ⟨⟨c,d⟩,_,_,base,_,ax⟩ := r
  obtain ⟨c',d'⟩ := r'
  have o := (show lowCopy V _ _ _ _ _ _ _ _ _ _ _ _ _ from base).ordinal
  have a := scaleCodes.rank h v
  have k₁ := v.ordinals h.1.1 (at_top _ _) _ m
  have hq := sc.image c.trans e ax
  have x₁ := sc.ofReturn c' d' ax
  have q₁ := hq.ofReturn c d q₀
  have t₁ := c.common d hq q₀ k₁ o (stageSquare.rank v h m Q) a
  have u₁ := c'.common d' sc ax k₁ o (stageSquare.rank v h m X) a
  have bt : V.mem s₁.B T := by rw [d.image]; exact (c.arrow.1.2 _ q₀).1
  have bu : V.mem s₁.B U := by rw [d'.image]; exact (c'.arrow.1.2 _ ax).1
  exact ⟨x₁,q₁,t₁,u₁,⟨bt,bu⟩,u₁.lift (hq.outside _ q₁.2.1),t₁.lift (sc.outside _ x₁.2.1),
    u₁.lift (c.target _ bt),t₁.lift (c'.target _ bu)⟩

end IU13B2.Dyadic.InternalTree.Loom
