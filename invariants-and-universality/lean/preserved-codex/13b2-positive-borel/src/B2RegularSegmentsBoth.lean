import B2RegularChart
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


variable (s₃ : stageCollapse V L I J U F α β P A T f π R)

include s₃ in
theorem stageCollapse.towers (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (nw : V.mem n V.omega) :
    stageTower V (V.app (V.app f L) n) :=
  (stageTower.shift (s₃.copy.elementary nw).2 (s₃.diagram.diagram.ranks _ nw)
    (s₃.copy.placed.tree.diagram.ranks _ nw) (s₃.drop.1.2.1 _ nw).1).mpr
    (s₃.copy.placed.tree.towers h v x nw)

include s₃ in
theorem stageCollapse.segments (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) :
    ∃ D C, stageSegments V L U α D ∧
      stageSegments V (V.app f L) (V.app f U) (V.app f α) C ∧
      ∀ n, V.mem n V.omega → V.app (V.app R n) (V.app C n) = V.app D n := by
  have base := s₃.copy.placed.tree
  have t i (w : V.mem i V.omega) := base.towers h v x w
  obtain ⟨D,a⟩ := s₃.original.1.segments base.levels t
  obtain ⟨C,b⟩ := s₃.drop.1.segments s₃.diagram.levels (fun _ r => s₃.towers h v x r)
  refine ⟨_,_,a,b,?_⟩
  intro n w
  have e := (s₃.copy.elementary w).2
  have q := b.2 _ w
  have y := (stageLevel.image e (s₃.diagram.diagram.ranks _ w) (base.diagram.ranks _ w)
    (s₃.drop.1.2.1 _ w).1 q.1).mp q.2.1
  rw [s₃.values _ w] at y
  exact (t _ w).same (s₃.original.1.2.1 _ w).1 (s₃.original.1.2.1 _ w).2
    (a.2 _ w).1 (a.2 _ w).2.1 (e.1.2 _ q.1).1 y


end IU13B2.Dyadic.InternalTree.Loom
