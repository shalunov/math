import B2OwnRoundFixed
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



theorem stageLevel.fixedCommon (l : stageLevel V T η A)
    (a : V.isTrans T) (b : V.isTrans X) (at₁ : V.mem A T)
    (tr : V.isTrans A)
    (e : Elementary V T X f) (et : V.mem η T) (o : V.Ordinal η)
    (top : V.app f A = A) (fix : ∀ i, V.mem i (V.succ η) → V.app f i = i) :
    ∀ x, V.mem x A → V.app f x = x := by
  obtain ⟨_,st,Y,yt,H,ht,rfl,h,y⟩ := l
  have p := innerEmbedding.ofFull e a b
  have hs : V.app f (V.succ η) = V.succ (V.app f η) :=
    (p.read (relativeTicket.succ V 0 1) (push (V.succ η) (V.env η))
      (by rintro (_|_); exact st; exact et)).mp rfl
  rw [fix _ (at_top _ _)] at hs
  have g : rowLevels V X (V.app f (V.succ η)) (V.app f Y) (V.app f H) :=
    (p.read (rowLevels.ticket V 0 1 2) (push (V.succ η) (push Y (V.env H)))
      (by rintro (_|_|_); exact st; exact yt; exact ht)).mp h
  rw [hs] at g
  have hy := (e.atPair_iff a b ht (a _ ht _ y)).mpr y
  rw [top,fix _ (at_top _ _)] at hy
  have sub := g.commonSub h tr b a (e.1.2 _ yt).1 at₁ hy o
  have mv : ∀ i, V.mem i (V.succ η) → V.sub (V.app f (V.app H i)) (V.app H i) := by
    intro i u
    have q := (h.1.2 _ u).2
    have eq := (e.atPair_iff a b ht (a _ ht _ q)).mpr q
    rw [fix _ u] at eq
    rw [←map_at g.1 eq]
    exact sub _ u
  rw [← map_at h.1 y]
  exact h.fixedCommon a yt o e b mv _ (at_top _ _)

end IU13B2.Dyadic.InternalTree.Loom
