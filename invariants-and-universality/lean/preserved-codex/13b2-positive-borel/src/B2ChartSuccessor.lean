import B2ChartPlaced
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


theorem chartPlaced.successor (h : chartPlaced V L I J U F P A T f)
    (nw : V.mem n V.omega) (p : chartPred V (V.app f I) k n)
    (r : StageArrow V (V.app f J) k (V.succ n) i) (s : StageArrow V J k (V.succ n) j)
    (a₁ : chartOn V f (V.app L k) π) (b₁ : chartOn V f (V.app L n) σ)
    (c₁ : chartOn V f (V.app L (V.succ n)) τ) :
    chartComputation V (V.app (V.app f L) n) i j π σ τ := by
  have pr := (h.hull.predecessor h.order h.tree.forward nw).mp p
  have kw := (pr.early h.tree.forward nw).1
  have sw := V.laws.infinity.1.2 _ nw
  have d := h.tree.orig
  have ja := h.issued kw sw s
  have e := h.diag.unique _ _ _ _ r ((h.hull.arrow h.arrows kw sw ja).mpr s)
  have m := (d.admissible _ _ _ kw sw (.inr pr.1) s).1
  have span := (h.tree.edges _ _ _ nw pr s).span (d.ranks _ kw) (d.ranks _ sw) m
  rw [h.read nw,e]
  exact a₁.compute b₁ c₁ h.hull h.choice (h.nodes kw) (h.nodes sw) (h.nodes nw)
    ja (d.ranks _ sw) m span

theorem chartPlaced.commute (h : chartPlaced V L I J U F P A T f)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (p : TreeStep V I k n)
    (r : StageArrow V (V.app f J) k n i) (s : StageArrow V J k n j)
    (a₁ : chartOn V f (V.app L k) π) (b₁ : chartOn V f (V.app L n) σ)
    (x : V.obj) (xm : V.mem x (V.app (V.app f L) k)) :
    V.app σ (V.app i x) = V.app j (V.app π x) := by
  have ja := h.issued kw nw s
  have e := h.diag.unique _ _ _ _ r ((h.hull.arrow h.arrows kw nw ja).mpr s)
  rw [h.read kw] at xm
  rw [e]
  exact a₁.square b₁ h.hull (h.nodes kw) (h.nodes nw) ja
    (h.tree.orig.admissible _ _ _ kw nw p s).1 x xm

theorem chartOn.unique (p : chartOn V f X π) (q : chartOn V f X σ)
    (h : chartHull V P A T f) : π = σ := by
  apply V.map_ext p.1 q.1
  intro x u
  obtain ⟨a,b⟩ := p.lands h u
  obtain ⟨c,d⟩ := q.lands h u
  exact h.c.injective _ _ a c (b.trans d.symm)


end IU13B2.Dyadic.InternalTree.Loom
