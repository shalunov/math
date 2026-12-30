import B2RebaseMount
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



def carried (V : ZFCModel.{0}) (Y e f u z : V.obj) :=
  (V.mem (V.app u (V.app f z)) Y ∧ V.app e (V.app u (V.app f z)) = z)

variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)

include s₃ in
theorem stagePreparation.carry (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (ob : Inaccessible V β)
    (nw : V.mem n V.omega) (w : V.mem V.omega μ)
    (z : belowCriticalClosed V μ (V.app L n))
    (C : V.obj) (size : V.AtMost C β) (s' : V.sub C (V.app D n)) (ct : V.isTrans C) :
    ∃ j Y u e, initialCompression V Q D i n C β j Y u e ∧
      ∀ z, V.mem z A → V.mem z (V.app D n) → carried V Y e f u z := by
  obtain ⟨j,t,r⟩ := s₃.sectionAt h v x ob.1.1 ob.2.1 nw w z
  obtain ⟨m,H',v',d⟩ := s₃.collapsed.regularRoot h v x s₃.full
  obtain ⟨Y,u,e,q,y⟩ := t.foldInRank ⟨ob.1,.inr ob.2.1⟩ size s' ct
    s₃.collapsed.rootHeight.2 m v'
  rw [← d] at y
  refine ⟨j,Y,u,e,⟨t,q,y,?_⟩,?_⟩
  · intro a b c
    have p := s₃.inside nw b (s' _ c)
    have f₁ := (r _ p).trans (s₃.common nw b p)
    exact ⟨p,(q.agrees _ p (f₁.symm ▸ c)).trans f₁⟩
  intro z₁ a m₁
  have c := s₃.collapsed.copy
  have h₁ := (s₃.touch nw a).mpr m₁
  have h₂ := c.placed.tree.diagram.ranks _ nw _ (s₃.full.2 _ nw).1 _ m₁
  exact ⟨(q.chart.arrow.1.2 _ h₁).1,(q.commutes _ h₁).trans ((r _ h₁).trans
    ((c.nodes _ nw).read c.placed.hull a h₂ (c.placed.nodes nw)))⟩

end IU13B2.Dyadic.InternalTree.Loom
