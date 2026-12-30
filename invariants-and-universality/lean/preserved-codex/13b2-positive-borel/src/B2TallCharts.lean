import B2TallClosure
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


theorem fixedFrame.towersAtCard (d : fixedFrame V L I J U F)
    (h : uncountableHeight V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (nw : V.mem n V.omega) : stageTower V (V.app L n) := by
  have z := V.laws.infinity.1.1
  obtain ⟨b,u⟩ := d.diagram.arrow _ _ z nw (d.root _ nw)
  have t := d.diagram.admissible _ _ _ z nw (d.root _ nw) u
  rw [x] at t
  exact (stageTower.shift t (v.trans h.1.1 (at_top _ _)) (d.diagram.ranks _ nw)
    (h.omega v)).mp ((h.row v).tower)

section
variable (s₃ : stageCollapse V L I J U F α β P A T f π R)
include s₃ in
theorem stageCollapse.towersAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (nw : V.mem n V.omega) :
    stageTower V (V.app (V.app f L) n) :=
  (stageTower.shift (s₃.copy.elementary nw).2 (s₃.diagram.diagram.ranks _ nw)
    (s₃.copy.placed.tree.diagram.ranks _ nw) (s₃.drop.1.2.1 _ nw).1).mpr
    (s₃.copy.placed.tree.towersAtCard h v x nw)
end

section
variable (s₃ : stageCollapse V L I J U F α β P A T f π R)
include s₃ in
theorem stageCollapse.segmentsAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) :
    ∃ D C, stageSegments V L U α D ∧
      stageSegments V (V.app f L) (V.app f U) (V.app f α) C ∧
      ∀ n, V.mem n V.omega → V.app (V.app R n) (V.app C n) = V.app D n := by
  have base := s₃.copy.placed.tree
  have t i (w : V.mem i V.omega) := base.towersAtCard h v x w
  obtain ⟨D,a⟩ := s₃.original.1.segments base.levels t
  obtain ⟨C,b⟩ := s₃.drop.1.segments s₃.diagram.levels (fun _ r => s₃.towersAtCard h v x r)
  refine ⟨_,_,a,b,?_⟩
  intro n w
  have e := (s₃.copy.elementary w).2
  have q := b.2 _ w
  have y := (stageLevel.image e (s₃.diagram.diagram.ranks _ w) (base.diagram.ranks _ w)
    (s₃.drop.1.2.1 _ w).1 q.1).mp q.2.1
  rw [s₃.values _ w] at y
  exact (t _ w).same (s₃.original.1.2.1 _ w).1 (s₃.original.1.2.1 _ w).2
    (a.2 _ w).1 (a.2 _ w).2.1 (e.1.2 _ q.1).1 y
end

section
variable (s₃ : stageCollapse V L I J U F α β P A T f π R)
include s₃ in
theorem stageCollapse.firstAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (bw : V.mem V.omega β)
    (a : stageSegments V L U α D)
    (b : stageSegments V (V.app f L) (V.app f U) (V.app f α) Q)
    (y : V.app π (V.app Q V.empty) = V.app D V.empty) :
    ∃ i, stageChart V (V.app Q V.empty) (V.app D V.empty) i ∧
      ∀ z, V.mem z (V.app Q V.empty) → V.app i z = V.app π z := by
  have w := V.laws.infinity.1.1
  have c := s₃.copy
  have r := c.placed.tree
  have e := c.elementary w
  rw [c.family.start] at e
  have tx := s₃.diagram.diagram.ranks _ w
  have ty := r.diagram.ranks _ w
  have bx := (e.2.1.2 _ s₃.domain).1
  rw [s₃.start] at bx
  obtain ⟨g,q⟩ := r.diagram.arrow _ _ w w (.inl rfl)
  have hi := (s₃.original.2 _ w).2 _ q
  rw [fixedReflexive r.diagram w q _ bx] at hi
  have o := s₃.original.1.2.1 _ w
  have big := o.2.1 _ hi _ bw
  have z := (s₃.original.2 _ w).1
  have p := a.2 _ w
  have u := b.2 _ w
  obtain ⟨i,t,l⟩ := fixedRestrict e.2 tx ty u.1
  rw [y] at t
  refine ⟨i,?_,l⟩
  have l' := p.2.1
  rw [x] at o z l'
  exact (stageRegular.baseAtCard h v o.1 o.2 big z l').stageChart p.2.2 u.2.2
    (chartCount.subset e.1 (tx _ u.1)) t
end

theorem stageCollapse.prepareAtCard (r : stageCollapse V L I J U F α β P A T f π R)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (bw : V.mem V.omega β) :
    ∃ D Q i, stagePreparation V L I J U F α β P A T f π R D Q i := by
  obtain ⟨D,Q,a,b,y⟩ := r.segmentsAtCard h v x
  have e := y _ V.laws.infinity.1.1
  rw [r.copy.family.start] at e
  obtain ⟨i,t,s'⟩ := r.firstAtCard h v x bw a b e
  have p := r.copy.placed.tree
  exact ⟨_,_,_,r,a,b,y,t,s',
    fun _ _ _ k n l m => a.strict r.original.1 p (fun _ z => p.towersAtCard h v x z) k n l m,
    fun _ _ _ k n l m => b.strict r.drop.1 r.diagram (fun _ z => r.towersAtCard h v x z) k n l m⟩

end IU13B2.Dyadic.InternalTree.Loom
