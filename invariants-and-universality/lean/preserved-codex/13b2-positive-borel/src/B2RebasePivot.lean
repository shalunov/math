import B2RebaseRestriction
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



def secondMount (V : ZFCModel.{0}) (π u X D Y A B f k ℓ I K Z P E F L q : V.obj) :=
  replaced V π u A B f k ℓ I K Z P E F L q ∧
    raisedCopy V X D Y A (lowered V π u B) (lowered V π u f) k (lowered V π u ℓ)
      (lowered V π u I) K Z (lowered V π u P) (lowered V π u E) (lowered V π u F)
      (lowered V π u L) (lowered V π u q)

theorem lowCopy.pivot (c : lowCopy V A B f k ℓ I K Z P E F L q)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (w : Inaccessible V σ) (v' : levels V σ H') (x : X = V.app H' σ)
    (p : rebase V Y N e A) (y : chartInsert V Y) (d : stageDecoder V Y)
    (t : V.isTrans D) (r : V.mem D X) (s' : V.mem Y D) (m : V.mem k A)
    (l : ∀ z ∈ lowData (V := V) B f ℓ I P E F L q, carried V Y e π u z) :
    secondMount V π u X D Y A B f k ℓ I K Z P E F L q := by
  have omega : V.mem V.omega A := by rw [a]; exact rank_omega_mem h v
  have s := c.reindex p y (p.source _ p.low _ omega) h v a m l
  refine ⟨s,?_⟩
  unfold replaced at s
  exact s.restrict h v a w v' x (l ℓ (by simp [lowData])).1 p.source d t r s'
    (t _ s' _ p.low) m (l B (by simp [lowData])).1

theorem initialCompression.base {C : V.obj} (c : initialCompression V Q D i n C β j Y u e)
    (r : V.isTrans C) (l : V.mem A C) : rebase V Y (V.app D n) e A :=
  ⟨c.fold.chart.target,c.before.target,c.fold.embedding,c.fold.cover _ l,c.fold.fixed _ l,
    fun _ x => c.fold.fixed _ (r _ l _ x)⟩

end IU13B2.Dyadic.InternalTree.Loom
