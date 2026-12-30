import B2FixedTreeAlternative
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

/-- Order and elementary stage tables of the larger tree. No prescribed
    restriction maps, charts, or iterability hypothesis occur here. -/
structure fixedFrame (V : ZFCModel.{0}) (L I J U F : V.obj) : Prop where
  levels : V.Map L V.omega U
  diagram : OriginalTreeDiagram V L I J F
  forward : chartForward V I
  trans : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k
  pred : ∀ n, V.mem n V.omega → ∃ k, chartPred V I k n
  root : ∀ n, V.mem n V.omega → TreeStep V I V.empty n

theorem chartTree.frame (g : chartTree V L I J U F) : fixedFrame V L I J U F :=
  ⟨g.levels,g.orig,g.forward,g.trans,g.pred,g.root⟩

theorem fixedRestrict (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (w : V.mem Q X) :
    ∃ i, Elementary V Q (V.app j Q) i ∧ ∀ x, V.mem x Q → V.app i x = V.app j x := by
  have m : Lift.TruthAlgebra V X Y j := by
    refine ⟨e.1,e.2.1,?_⟩
    intro n v U W u w'
    obtain ⟨H,h,r⟩ := actual_least_closed_family u w'
    exact ⟨H,h,fun D E t => e.2.2 n v U W u w' D E ((r _ _).mp t)⟩
  exact m.restrict a b w

theorem fixedReflexive (d : OriginalTreeDiagram V L I J F)
    (iw : V.mem i V.omega) (v : StageArrow V J i i j) :
    ∀ x, V.mem x (V.app L i) → V.app j x = x := by
  have t : TreeStep V I i i := .inl rfl
  have a := d.admissible _ _ _ iw iw t v
  intro x h
  exact a.2.1 _ _ (a.1.2 _ h).1 h (d.cocycle _ _ _ _ _ _ iw iw iw t t v v v x h).symm

structure fixedLevels (V : ZFCModel.{0}) (L I J U F Q L' : V.obj) : Prop where
  frame : fixedFrame V L I J U F
  domain : V.Map L' V.omega (V.sUnion U)
  start : V.app L' V.empty = Q
  inside : ∀ i, V.mem i V.omega → V.mem (V.app L' i) (V.app L i)
  trans : ∀ i, V.mem i V.omega → V.isTrans (V.app L' i)
  value : ∀ i k j, V.mem i V.omega → V.mem k V.omega → TreeStep V I i k →
    StageArrow V J i k j → V.app j (V.app L' i) = V.app L' k

end IU13B2.Dyadic.InternalTree.Loom
