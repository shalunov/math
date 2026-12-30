import B2EarlierResult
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

theorem subtreeLow.stock (g : subtreeLow a₁)
    (h : Inaccessible V η) (v : levels V η L) (p : A = V.app L η) :
    earlierStock V V.omega A κ ℓ a₁.I a₁.K a₁.Z a₁.V₀ a₁.E₁ a₁.E₂ := by
  have offer {X Y E : V.obj} (x : V.mem X A) (y : V.mem Y A)
      (m : V.Map E (V.power X) (V.power Y)) : earlierTable V A X Y E := by
    rw [p] at x y ⊢
    exact earlierTable.rank h v x y m
  exact ⟨a₁.issuer.kell,g.width,g.labels,g.tuples,g.src,g.dst,g.unary,g.binary,
    fun x _ => (a₁.edge.labels x).trans subtreeTuples.distinct.symm,
    fun x _ => (a₁.edge.tuples x).trans subtreeTuples.plain.symm,
    earlierProduct.iff.mpr a₁.edge.sourcePairs,earlierProduct.iff.mpr a₁.edge.targetPairs,
    offer g.tuples g.labels a₁.edge.table,offer g.src g.dst a₁.edge.table₂⟩

theorem fixedSlice.contract (p : fixedSlice a₁ a₂) (g : subtreeLow a₂) :
    earlierContract V Q κ ℓ a₁.T a₁.f a₂.T a₂.f := by
  have z := a₂.jumps g.crit
  have t := a₂.step.1
  refine ⟨by rw [p.target]; exact (a₁.step.1.2 _ p.inside).2,a₂.after,t,?_,?_,
    _,(t.2 _ g.crit).2,a₁.after _ (p.target.symm ▸ (a₁.step.1.2 _ p.inside).1) _
      (t.2 _ g.crit).1,z.2.1⟩
  · intro x y v
    have r := (pair_domain t v).1
    rw [← map_at t v,p.acts _ r]
    exact (a₁.step.1.2 _ (a₁.before _ p.inside _ r)).2
  intro x v
  have b := (t.2 _ (a₂.before _ g.crit _ v)).2
  rwa [z.1 _ v] at b

end IU13B2.Dyadic.InternalTree.Loom
