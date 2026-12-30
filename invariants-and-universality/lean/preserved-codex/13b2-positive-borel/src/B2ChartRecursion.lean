import B2ChartSuccessor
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


/-- Start with the fixed inverse collapse on the root. The successor
    equations alone, using only the prescribed arrows and earlier charts,
    have a unique solution represented by a single internal graph. -/
theorem chartPlaced.recursion (h : chartPlaced V L I J U F P A T f)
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

structure chartCopy (V : ZFCModel.{0}) (L I J U F P A T f π R : V.obj) : Prop where
  placed : chartPlaced V L I J U F P A T f
  root : chartOn V f (V.app L V.empty) π
  run : chartRecursion V (V.app f L) L (V.app f I) (V.app f J) J π R
  unique : ∀ D, chartRecursion V (V.app f L) L (V.app f I) (V.app f J) J π D → D = R
  nodes : ∀ n, V.mem n V.omega → chartOn V f (V.app L n) (V.app R n)

theorem chartTree.copy (d : chartTree V L I J U F) (params : List V.obj) :
    ∃ P A T f π R, chartCopy V L I J U F P A T f π R ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨P,A,T,f,h,m⟩ := d.place params
  obtain ⟨π,p⟩ := h.hull.make (h.nodes V.laws.infinity.1.1)
  obtain ⟨R,r,q,t⟩ := h.recursion p
  exact ⟨P,A,T,f,π,R,⟨h,p,r,q,t⟩,m⟩

theorem chartCopy.elementary (c : chartCopy V L I J U F P A T f π R)
    (nw : V.mem n V.omega) :
    Count V (V.app (V.app f L) n) ∧
      Elementary V (V.app (V.app f L) n) (V.app L n) (V.app R n) := by
  rw [c.placed.read nw]
  exact ⟨c.placed.hull.count (c.placed.nodes nw),
    (c.nodes _ nw).elementary c.placed.hull (c.placed.nodes nw)⟩

theorem chartCopy.squares (c : chartCopy V L I J U F P A T f π R)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (p : TreeStep V I k n)
    (r : StageArrow V (V.app f J) k n i) (s : StageArrow V J k n j)
    (x : V.obj) (xm : V.mem x (V.app (V.app f L) k)) :
    V.app (V.app R n) (V.app i x) = V.app j (V.app (V.app R k) x) :=
  c.placed.commute kw nw p r s (c.nodes _ kw) (c.nodes _ nw) _ xm


end IU13B2.Dyadic.InternalTree.Loom
