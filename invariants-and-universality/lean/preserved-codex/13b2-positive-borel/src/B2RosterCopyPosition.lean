import B2RosterCopyMatched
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


structure countedPosition (V : ZFCModel.{0}) (X T T' i i' f π u B D Q Y : V.obj) : Prop where
  witness : ∃ j g D' p, Elementary V T T' j ∧ Elementary V (V.app f T') T g ∧
    (∀ z, V.mem z X → V.app j (V.app i z) = V.app i' z) ∧
    (∀ x, V.mem x (V.app f T') → V.app j (V.app g x) = V.app π x) ∧
    D' = V.app g Q ∧ V.mem D' (V.app i D) ∧ V.app j D' = Y ∧
    V.mem g T ∧ V.mem p T ∧ stageChart V Q D' p ∧
    (∀ x, V.mem x Q → V.app p x = V.app g x) ∧
    V.mem (V.app f B) Q ∧ (∀ x, V.mem x (V.app f B) → V.app p x = V.app u x)

variable {M₁ M₂ M₃ : V.obj}

theorem stagePreparation.rosterAt
    (s₃ : stagePreparation V L I J U F α β P A M₁ f π R D Q i)
    (nw : V.mem n V.omega) (t : V.atPair I V.empty n) (g : StageArrow V J V.empty n i')
    (h : Inaccessible V σ) (v₀ : levels V σ H) (x : V.app L V.empty = V.app H σ)
    (a : Elementary V (V.app L V.empty) T j) (b₁ : V.isTrans T)
    (bb : Inaccessible V β)
    (b : V.mem B A) (b₂ : V.mem B (V.app D n))
    (d : rosterMatch V (V.app L V.empty) T (V.app L n) j i' f (V.app R n) u B) :
    countedPosition V (V.app L V.empty) T (V.app L n) j i' f (V.app R n) u B
      (V.app D V.empty) (V.app Q n) (V.app D n) := by
  obtain ⟨ct,k,g₁,y,z,eq,r,h₁,gt,pt⟩ := d
  have m := s₃.collapsed.copy.placed
  have l := s₃.small.2 _ nw
  rw [m.read nw] at l
  have ft := m.hull.trans (m.nodes nw) (m.tree.diagram.ranks _ nw)
  have o := (s₃.full.2 _ V.laws.infinity.1.1).1
  have e := (r _ l.1).trans (s₃.align _ nw)
  obtain ⟨p,v,d₁⟩ := fixedRestrict z ft b₁ l.1
  have l' := (s₃.touch nw b).mpr b₂
  have pi := pt _ l.1 l.2.2 ⟨_,l'⟩ p v d₁
  have st := z.transitive ft b₁ l.1 l.2.2
  have air := m.tree.diagram.ranks _ nw
  have c := chartCount.subset (m.hull.count (m.nodes nw)) (ft _ l.1)
  have s₀ : chartBase V (V.app L V.empty) := x.symm ▸ chartBase.rank h v₀
  have tx := m.tree.diagram.ranks _ V.laws.infinity.1.1
  have c₀ : chartSmall V (V.app L V.empty) := x.symm ▸ chartSmall.regular h.2.1 h.2.2.1 v₀
  have a' := m.tree.diagram.admissible _ _ _ V.laws.infinity.1.1 nw (.inr t) g
  have r₁ := c₀.rigid a tx b₁ s₀.omega l.2.2 c ⟨_,l'⟩
  have r₂ := c₀.rigid a' tx air s₀.omega l.2.2 c ⟨_,l'⟩
  have fx := eq _ (c₀.contains l.2.2 c).2
  rw [r₁.2,r₂.2] at fx
  obtain ⟨sm,wo⟩ := s₃.smallAbove bb.1.1 bb.2.1 nw ct
  have ch := stageChart.pullSection y b₁ air (s₀.lists tx b₁ a).omega r₁.1
    (z.1.2 _ l.1).1 pi v l.2.2 st (fx.symm ▸ c) (e.symm ▸ sm) (e.symm ▸ wo)
  refine ⟨_,_,_,_,y,z,eq,r,rfl,?_,e,gt,pi,ch,d₁,l',?_⟩
  · apply (y.mem_iff (z.1.2 _ l.1).1 (a.1.2 _ o).1).mp
    rw [e,eq _ o]
    exact s₃.outerStrict _ _ _ V.laws.infinity.1.1 nw t g
  intro x m₀
  exact (d₁ _ (l.2.2 _ l' _ m₀)).trans (h₁ _ m₀).2

end IU13B2.Dyadic.InternalTree.Loom
