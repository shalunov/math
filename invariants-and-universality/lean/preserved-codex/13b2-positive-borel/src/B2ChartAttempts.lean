import B2ChartEnumerate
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


theorem chartCopy.rootMap (c : chartCopy V L I J U F P A T f π R) :
    Elementary V (V.app (V.app f L) V.empty) (V.app L V.empty) π := by
  rw [← c.run.start]
  exact (c.elementary V.laws.infinity.1.1).2

/-- The alternative is a rank on the actual entire finite-attempt tree.
    There is no preselected branch, enumeration, or no-rank premise. -/
theorem chartCopy.attempts (c : chartCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) :
    ∃ D Z, (∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty (V.app f I) E
      (V.app f J) π (V.app L V.empty) x) ∧
      (∀ x y, V.atPair Z x y ↔ V.mem x D ∧ V.mem y D ∧ ActualAttemptExtends V x y) ∧
      (OriginalGoodAttemptLimit V (V.app f L) (V.app f I) π (V.app L V.empty) ∨
        ∃ θ r, V.Ordinal θ ∧ V.Map r D θ ∧
          ∀ x y, V.mem x D → V.mem y D → V.atPair Z x y → V.mem (V.app r x) (V.app r y)) :=
  actual_attempt_tree_dichotomy c.placed.diag
    (c.placed.hull.forward c.placed.order c.placed.tree.forward)
    (c.placed.hull.naturals c.placed.stages c.placed.values c.placed.tree.levels).1
    e.total e.unique e.index (fun i z => (e.2 i z).1)

theorem chartCopy.test (c : chartCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) :
    SameModelCopiedBranch V (V.app f L) (V.app f I) (V.app f J) E π (V.app L V.empty) (V.app f U)
      ↔ ¬ CopyPositionRank V (V.app f L) (V.app f I) (V.app f J) π (V.app L V.empty) := by
  apply actual_same_model_copied_branch_iff_unranked c.placed.diag
    (c.placed.hull.forward c.placed.order c.placed.tree.forward)
    (c.placed.hull.transitive c.placed.order c.placed.tree.trans)
    (c.placed.hull.naturals c.placed.stages c.placed.values c.placed.tree.levels).1 _
    e.unique e.index (fun i z => (e.2 i z).1) c.rootMap
  intro i z
  obtain ⟨a,p,m,_⟩ := e.total i z
  exact ⟨a,p,m⟩


end IU13B2.Dyadic.InternalTree.Loom
