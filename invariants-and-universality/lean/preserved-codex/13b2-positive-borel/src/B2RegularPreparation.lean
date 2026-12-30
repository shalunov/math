import B2RegularStart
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



structure stagePreparation (V : ZFCModel.{0}) (L I J U F α β P A T f π R D Q i : V.obj) : Prop where
  collapsed : stageCollapse V L I J U F α β P A T f π R
  full : stageSegments V L U α D
  small : stageSegments V (V.app f L) (V.app f U) (V.app f α) Q
  align : ∀ n, V.mem n V.omega → V.app (V.app R n) (V.app Q n) = V.app D n
  root : stageChart V (V.app Q V.empty) (V.app D V.empty) i
  reads : ∀ z, V.mem z (V.app Q V.empty) → V.app i z = V.app π z
  outerStrict : ∀ k n g, V.mem k V.omega → V.mem n V.omega → V.atPair I k n →
    StageArrow V J k n g → V.mem (V.app D n) (V.app g (V.app D k))
  innerStrict : ∀ k n g, V.mem k V.omega → V.mem n V.omega → V.atPair (V.app f I) k n →
    StageArrow V (V.app f J) k n g → V.mem (V.app Q n) (V.app g (V.app Q k))

theorem stageCollapse.prepare (r : stageCollapse V L I J U F α β P A T f π R)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (bw : V.mem V.omega β) :
    ∃ D Q i, stagePreparation V L I J U F α β P A T f π R D Q i := by
  obtain ⟨D,Q,a,b,y⟩ := r.segments h v x
  have e := y _ V.laws.infinity.1.1
  rw [r.copy.family.start] at e
  obtain ⟨i,t,s'⟩ := r.first h v x bw a b e
  have p := r.copy.placed.tree
  exact ⟨_,_,_,r,a,b,y,t,s',
    fun _ _ _ k n l m => a.strict r.original.1 p (fun _ z => p.towers h v x z) k n l m,
    fun _ _ _ k n l m => b.strict r.drop.1 r.diagram (fun _ z => r.towers h v x z) k n l m⟩


end IU13B2.Dyadic.InternalTree.Loom
