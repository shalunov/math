import B2ChartPrefix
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


/-- The finite attempt at k is based at the transported root j*₀ₖ ∘ π
    and targets L(k). It is not yet a branch into the original root. -/
def chartTrace (V : ZFCModel.{0}) (I J E R k n p ρ Q g : V.obj) :=
  ActualAttemptNode V V.omega V.empty I E J ρ Q (V.ordered n (V.ordered p g)) ∧
    ∀ i σ, V.atPair g i σ → NodeCanonicalRow V n E J k (V.app R k) i σ

theorem chartCopy.trace (c : chartCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) (kw : V.mem k V.omega)
    (path : chartPath V V.omega V.empty I k n p)
    (j₀ : StageArrow V J V.empty k j) :
    ∃ ρ g, V.Map ρ (V.app (V.app f L) V.empty) (V.app L k) ∧ SeedPullFunc V π j ρ ∧
      chartTrace V (V.app f I) (V.app f J) E R k n p ρ (V.app L k) g := by
  have z := V.laws.infinity.1.1
  have h := c.placed
  have p₀ := h.tree.root _ kw
  have m := (h.tree.orig.admissible _ _ _ z kw p₀ j₀).1
  obtain ⟨ρ,u,b⟩ := actual_seed_pull_function c.rootMap.1 m
  obtain ⟨nw,zero,l,a,s,t⟩ := path.collapse h kw
  have base i x (r : StageArrow V (V.app f J) V.empty k i)
      (v : V.mem x (V.app (V.app f L) V.empty)) :
      V.atPair ρ x (V.app (V.app R k) (V.app i x)) := by
    rw [c.squares z kw p₀ r j₀ x v,c.run.start,← seed_pull_function_read c.rootMap.1 m u b v]
    exact (u.2 _ v).2
  obtain ⟨g,y,r⟩ := actual_attempt_canonical_node h.diag nw zero kw l a s
    (fun _ _ h => (t _).mpr ⟨_,h⟩)
    (fun i w => ⟨_,(e.1.choose_spec.2 _ w).2,(e.2 _ w).2.1⟩)
    e.unique (fun i w => (e.2 _ w).1) (c.elementary kw).2 base
  exact ⟨ρ,g,u,b,y,r⟩


end IU13B2.Dyadic.InternalTree.Loom
