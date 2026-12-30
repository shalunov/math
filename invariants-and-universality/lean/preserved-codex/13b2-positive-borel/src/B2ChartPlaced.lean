import B2ChartUnique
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


/-- The chosen fragment contains the original tree tables before any
    one of the comparison charts has been selected. -/
structure chartPlaced (V : ZFCModel.{0}) (L I J U F P A T f : V.obj) : Prop where
  tree : chartTree V L I J U F
  hull : chartHull V P A T f
  choice : chartFinds V A
  stages : V.mem L A
  order : V.mem I A
  arrows : V.mem J A
  values : V.mem U A
  bound : V.mem F A

theorem chartTree.place (t : chartTree V L I J U F) (params : List V.obj) :
    ∃ P A T f, chartPlaced V L I J U F P A T f ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨P,A,T,f,h,d,m⟩ := chartFinds.hull V (L :: I :: J :: U :: F :: params)
  exact ⟨P,A,T,f,⟨t,h,d,m _ (by simp),m _ (by simp),m _ (by simp),m _ (by simp),
    m _ (by simp)⟩,fun x w => m x (by simp [w])⟩


theorem chartPlaced.nodes (h : chartPlaced V L I J U F P A T f)
    (nw : V.mem n V.omega) : V.mem (V.app L n) A :=
  h.hull.entry h.tree.levels h.stages (h.hull.nats _ nw) nw

theorem chartPlaced.read (h : chartPlaced V L I J U F P A T f)
    (nw : V.mem n V.omega) : V.app (V.app f L) n = V.app f (V.app L n) :=
  (h.hull.naturals h.stages h.values h.tree.levels).2 _ nw

theorem chartPlaced.diag (h : chartPlaced V L I J U F P A T f) :
    OriginalTreeDiagram V (V.app f L) (V.app f I) (V.app f J) (V.app f F) :=
  h.hull.diagram h.stages h.values h.order h.arrows h.bound h.tree.trans
    h.tree.levels h.tree.orig

theorem chartPlaced.issued (h : chartPlaced V L I J U F P A T f)
    (iw : V.mem i V.omega) (kw : V.mem k V.omega)
    (g : StageArrow V J i k j) : V.mem j A := by
  obtain ⟨u,rfl,a⟩ := g
  obtain ⟨v,w,r⟩ := h.hull.rules.2.1 _ _ h.arrows
    (h.hull.c.hull.pairs _ _ (h.hull.nats _ iw) (h.hull.nats _ kw)) ⟨_,a⟩
  exact h.tree.orig.unique _ _ _ _ ⟨_,rfl,r⟩ ⟨_,rfl,a⟩ ▸ w

theorem chartPlaced.steps (h : chartPlaced V L I J U F P A T f)
    (n : V.obj) (nw : V.mem n V.omega) : ∃ k i j, chartPred V (V.app f I) k n ∧
      StageArrow V (V.app f J) k (V.succ n) i ∧ StageArrow V J k (V.succ n) j := by
  obtain ⟨k,p⟩ := h.tree.pred _ nw
  obtain ⟨j,r⟩ := h.tree.total nw p
  have kw := (p.early h.tree.forward nw).1
  have sw := V.laws.infinity.1.2 _ nw
  have w := h.issued kw sw r
  exact ⟨k,_,j,(h.hull.predecessor h.order h.tree.forward nw).mpr p,
    (h.hull.arrow h.arrows kw sw w).mpr r,r⟩


end IU13B2.Dyadic.InternalTree.Loom
