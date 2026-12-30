import B2WideHigh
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



variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)

include s₃ in
theorem stagePreparation.common (nw : V.mem n V.omega)
    (x₀ : V.mem x (V.app Q V.empty)) (xn : V.mem x (V.app Q n)) :
    V.app (V.app R n) x = V.app i x := by
  rw [s₃.reads _ x₀]
  have c := s₃.collapsed.copy
  have a := s₃.collapsed.diagram.diagram
  have w := V.laws.infinity.1.1
  have p := a.ranks _ w _ (s₃.small.2 _ w).1 _ x₀
  have q := a.ranks _ nw _ (s₃.small.2 _ nw).1 _ xn
  rw [c.placed.read w] at p
  rw [c.placed.read nw] at q
  obtain ⟨s',m⟩ := (c.nodes _ nw).lands c.placed.hull q
  obtain ⟨t,h⟩ := c.root.lands c.placed.hull p
  exact c.placed.hull.c.injective _ _ s' t (m.trans h.symm)

include s₃ in
theorem stagePreparation.sectionAt (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (ob : V.Ordinal β) (bw : V.mem V.omega β)
    (nw : V.mem n V.omega) (w : V.mem V.omega μ)
    (z : belowCriticalClosed V μ (V.app L n)) :
    ∃ j, stageChart V (V.app Q n) (V.app D n) j ∧
      ∀ y, V.mem y (V.app Q n) → V.app j y = V.app (V.app R n) y := by
  have r := s₃.collapsed
  have d := r.copy.placed.tree
  have t := d.diagram.ranks _ nw
  have a := r.diagram.diagram.ranks _ nw
  have b := r.original.1.2.1 _ nw
  have u := r.above ob nw _ bw
  have e := r.copy.elementary nw
  have l := s₃.small.2 _ nw
  have f' := s₃.full.2 _ nw
  obtain ⟨j,s,q⟩ := fixedRestrict e.2 a t l.1
  rw [s₃.align _ nw] at s
  have p : chartRanges V (V.app L V.empty) := x.symm ▸ chartRanges.rank h v
  obtain ⟨k,b'⟩ := d.diagram.arrow _ _ V.laws.infinity.1.1 nw (d.root _ nw)
  have j₀ := d.diagram.admissible _ _ _ V.laws.infinity.1.1 nw (d.root _ nw) b'
  have c := chartSmall.fromBelow (p.down j₀ r.rootHeight.1) t z w (t _ b.1 _ u)
  exact ⟨j,f'.2.1.arrow (r.original.2 _ nw).1 b.2 u t b.1 f'.1 c f'.2.2 l.2.2
    (chartCount.subset e.1 (a _ l.1)) s,q⟩

end IU13B2.Dyadic.InternalTree.Loom
