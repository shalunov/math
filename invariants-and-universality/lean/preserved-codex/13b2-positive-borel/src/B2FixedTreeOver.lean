import B2FixedTreeDichotomy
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

/-- A larger diagram, with each lower map its restriction. -/
structure fixedOver (V : ZFCModel.{0}) (L I J L' J' U' F' : V.obj) : Prop where
  levels : V.Map L' V.omega U'
  outer : OriginalTreeDiagram V L' I J' F'
  start : V.mem (V.app L V.empty) (V.app L' V.empty)
  acts : ∀ i k j b, V.mem i V.omega → V.mem k V.omega → TreeStep V I i k →
    StageArrow V J i k j → StageArrow V J' i k b →
    V.app b (V.app L i) = V.app L k ∧ ∀ t, V.mem t (V.app L i) → V.app b t = V.app j t

/-- At each prescribed node the shifted rank is defined on the actual
    attempt, with its value an ordinal in the corresponding larger model. -/
theorem fixedOver.atNode {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (kw : V.mem k V.omega) (a : StageArrow V J' V.empty k b) :
    V.mem (V.app W k) (V.app b D) ∧
    fixedMeasure V (V.app L' k) (V.app b D) (V.app b Z) (V.app b θ) (V.app b μ) ∧
    V.mem (V.app (V.app b μ) (V.app W k)) (V.app L' k) ∧
    V.Ordinal (V.app (V.app b μ) (V.app W k)) := by
  have z := V.laws.infinity.1.1
  have u := c.placed.tree.root k kw
  obtain ⟨j,j₁⟩ := c.placed.tree.orig.arrow _ _ z kw u
  obtain ⟨s,g⟩ := d.acts _ _ _ _ z kw u j₁ a
  have h := d.outer.admissible _ _ _ z kw u a
  have x := d.outer.ranks _ z
  have y := d.outer.ranks _ kw
  have w := r.shiftedMember c l q kw j₁ h x y d.start s g m.nodes tree
  have f := m.shift h x y
  have p := (f.rank.2 _ w).1
  exact ⟨w,f,y _ f.height _ p,ord_mem f.ordinal p⟩

end IU13B2.Dyadic.InternalTree.Loom
