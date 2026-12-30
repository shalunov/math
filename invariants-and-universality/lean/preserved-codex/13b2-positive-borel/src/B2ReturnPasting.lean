import B2ReturnSlice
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


theorem localMove.returnSliceRealized (a : localMove V δ W H κ ℓ θ R Y j A)
    (h : Inaccessible V η) (v : levels V η L) (x : X = V.app L η)
    (ax : V.mem A X) (y : V.mem a.T X) (i : V.mem a.I A) :
    returnSlice V X A κ ℓ a.T a.f a.I a.K a.E₁ a.E₂ a.W₀ a.q := by
  intro Q qa tq k t close
  subst X
  have tr := v.trans h.1.1 (at_top _ _)
  have u := tr _ ax _ qa
  obtain ⟨b,p⟩ := a.slice qa tq ⟨_,k⟩
  have w : V.mem b.T (V.app L η) := p.target.symm ▸ tr _ y _ (a.step.1.2 _ qa).1
  rw [← p.alphabet] at t close
  have g := b.returnQuotient h v rfl u t close
  have z := close.seed h v rfl u tq t b.edge.tuples
  have j : subtreeRead V Q b.T b.f b.I := (subtreeRead.iff b.step.1).mpr (b.issue.literalSpan tq b.after b.step.1 z).2.2.1
  have d := g.returnSmall v h u (p.labels.symm ▸ tr _ ax _ i) w
  rw [p.labels,p.alphabet,p.unary,p.binary] at g
  rw [p.labels] at j
  refine ⟨_,w,_,rank_map_mem h v u w b.step.1,_,d.1,_,d.2,p.returnContract k,g,j,
    fun x v => (p.quotient x v).1,?_⟩
  intro x y m
  obtain ⟨ax,eq⟩ := p.quotient _ (pair_domain b.edge.map m).1
  rw [← map_at b.edge.map m,eq]
  exact (a.edge.map.2 _ ax).2

end IU13B2.Dyadic.InternalTree.Loom
