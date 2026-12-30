import B2SubtreeDiagram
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


structure subtreePlaced (V : ZFCModel.{0}) (L I J U F P A T f : V.obj) : Prop where
  tree : subtree V L I J U F
  hull : chartHull V P A T f
  choice : chartFinds V A
  stages : V.mem L A
  order : V.mem I A
  arrows : V.mem J A
  values : V.mem U A
  bound : V.mem F A

theorem subtree.place (t : subtree V L I J U F) (params : List V.obj) :
    ∃ P A T f, subtreePlaced V L I J U F P A T f ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨P,A,T,f,h,d,m⟩ := chartFinds.hull V (L :: I :: J :: U :: F :: params)
  exact ⟨P,A,T,f,⟨t,h,d,m _ (by simp),m _ (by simp),m _ (by simp),m _ (by simp),
    m _ (by simp)⟩,fun x w => m x (by simp [w])⟩

theorem subtreePlaced.nodes (h : subtreePlaced V L I J U F P A T f)
    (nw : V.mem n V.omega) : V.mem (V.app L n) A :=
  h.hull.entry h.tree.levels h.stages (h.hull.nats _ nw) nw

theorem subtreePlaced.read (h : subtreePlaced V L I J U F P A T f)
    (nw : V.mem n V.omega) : V.app (V.app f L) n = V.app f (V.app L n) :=
  (h.hull.naturals h.stages h.values h.tree.levels).2 _ nw

theorem subtreePlaced.diag (h : subtreePlaced V L I J U F P A T f) :
    OriginalTreeDiagram V (V.app f L) (V.app f I) (V.app f J) (V.app f F) :=
  h.hull.diagram h.stages h.values h.order h.arrows h.bound h.tree.trans
    h.tree.levels h.tree.diagram

theorem subtreePlaced.issued (h : subtreePlaced V L I J U F P A T f)
    (iw : V.mem i V.omega) (kw : V.mem k V.omega)
    (g : StageArrow V J i k j) : V.mem j A := by
  obtain ⟨u,rfl,a⟩ := g
  obtain ⟨v,w,r⟩ := h.hull.rules.2.1 _ _ h.arrows
    (h.hull.c.hull.pairs _ _ (h.hull.nats _ iw) (h.hull.nats _ kw)) ⟨_,a⟩
  exact h.tree.diagram.unique _ _ _ _ ⟨_,rfl,r⟩ ⟨_,rfl,a⟩ ▸ w

theorem subtreePlaced.steps (h : subtreePlaced V L I J U F P A T f)
    (n : V.obj) (nw : V.mem n V.omega) : ∃ k i j, chartPred V (V.app f I) k n ∧
      StageArrow V (V.app f J) k (V.succ n) i ∧ StageArrow V J k (V.succ n) j := by
  obtain ⟨k,p⟩ := h.tree.pred _ nw
  obtain ⟨j,r⟩ := h.tree.total nw p
  have kw := (p.early h.tree.forward nw).1
  have sw := V.laws.infinity.1.2 _ nw
  have w := h.issued kw sw r
  exact ⟨k,_,j,(h.hull.predecessor h.order h.tree.forward nw).mpr p,
    (h.hull.arrow h.arrows kw sw w).mpr r,r⟩

theorem subtreePlaced.successor (h : subtreePlaced V L I J U F P A T f)
    (nw : V.mem n V.omega) (p : chartPred V (V.app f I) k n)
    (r : StageArrow V (V.app f J) k (V.succ n) i) (s : StageArrow V J k (V.succ n) j)
    (a₁ : chartOn V f (V.app L k) π) (b₁ : chartOn V f (V.app L n) σ)
    (c₁ : chartOn V f (V.app L (V.succ n)) τ) :
    chartComputation V (V.app (V.app f L) n) i j π σ τ := by
  have pr := (h.hull.predecessor h.order h.tree.forward nw).mp p
  have kw := (pr.early h.tree.forward nw).1
  have sw := V.laws.infinity.1.2 _ nw
  have d := h.tree.diagram
  have ja := h.issued kw sw s
  have e := h.diag.unique _ _ _ _ r ((h.hull.arrow h.arrows kw sw ja).mpr s)
  have m := (d.admissible _ _ _ kw sw (.inr pr.1) s).1
  have span := (h.tree.edges _ _ _ nw pr s).span (d.ranks _ kw) (d.ranks _ sw) m
  rw [h.read nw,e]
  exact a₁.compute b₁ c₁ h.hull h.choice (h.nodes kw) (h.nodes sw) (h.nodes nw)
    ja (d.ranks _ sw) m span

theorem subtreePlaced.commute (h : subtreePlaced V L I J U F P A T f)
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
    (h.tree.diagram.admissible _ _ _ kw nw p s).1 x xm

theorem subtreePlaced.recursion (h : subtreePlaced V L I J U F P A T f)
    (root : chartOn V f (V.app L V.empty) π) :
    ∃ C, chartRecursion V (V.app f L) L (V.app f I) (V.app f J) J π C ∧
      (∀ D, chartRecursion V (V.app f L) L (V.app f I) (V.app f J) J π D → D = C) ∧
      ∀ n, V.mem n V.omega → chartOn V f (V.app L n) (V.app C n) := by
  obtain ⟨C,B,m,t⟩ := h.hull.series h.stages h.tree.levels
  have r : chartRecursion V (V.app f L) L (V.app f I) (V.app f J) J π C := by
    refine ⟨⟨B,m⟩,?_,(t _ V.laws.infinity.1.1).unique root h.hull,?_⟩
    · intro n nw
      rw [h.read nw]
      exact (t _ nw).1
    intro n k i j nw p a b
    have kw := (p.early (h.hull.forward h.order h.tree.forward) nw).1
    exact h.successor nw p a b (t _ kw) (t _ nw) (t _ (V.laws.infinity.1.2 _ nw))
  exact ⟨C,r,fun _ u => u.unique r (h.hull.forward h.order h.tree.forward) h.steps,t⟩

structure subtreeCopy (V : ZFCModel.{0}) (L I J U F P A T f π R : V.obj) : Prop where
  placed : subtreePlaced V L I J U F P A T f
  root : chartOn V f (V.app L V.empty) π
  run : chartRecursion V (V.app f L) L (V.app f I) (V.app f J) J π R
  unique : ∀ D, chartRecursion V (V.app f L) L (V.app f I) (V.app f J) J π D → D = R
  nodes : ∀ n, V.mem n V.omega → chartOn V f (V.app L n) (V.app R n)

theorem subtree.copy (d : subtree V L I J U F) (params : List V.obj) :
    ∃ P A T f π R, subtreeCopy V L I J U F P A T f π R ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨P,A,T,f,h,m⟩ := d.place params
  obtain ⟨π,p⟩ := h.hull.make (h.nodes V.laws.infinity.1.1)
  obtain ⟨R,r,q,t⟩ := h.recursion p
  exact ⟨P,A,T,f,π,R,⟨h,p,r,q,t⟩,m⟩

theorem subtreeCopy.elementary (c : subtreeCopy V L I J U F P A T f π R)
    (nw : V.mem n V.omega) :
    Count V (V.app (V.app f L) n) ∧
      Elementary V (V.app (V.app f L) n) (V.app L n) (V.app R n) := by
  rw [c.placed.read nw]
  exact ⟨c.placed.hull.count (c.placed.nodes nw),
    (c.nodes _ nw).elementary c.placed.hull (c.placed.nodes nw)⟩

theorem subtreeCopy.squares (c : subtreeCopy V L I J U F P A T f π R)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (p : TreeStep V I k n)
    (r : StageArrow V (V.app f J) k n i) (s : StageArrow V J k n j)
    (x : V.obj) (xm : V.mem x (V.app (V.app f L) k)) :
    V.app (V.app R n) (V.app i x) = V.app j (V.app (V.app R k) x) :=
  c.placed.commute kw nw p r s (c.nodes _ kw) (c.nodes _ nw) _ xm


end IU13B2.Dyadic.InternalTree.Loom
