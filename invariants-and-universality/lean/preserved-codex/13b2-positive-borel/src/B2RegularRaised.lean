import B2RegularImage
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



def stageDrop (V : ZFCModel.{0}) (L I J U α β : V.obj) :=
  fixedDrop V L I J U α ∧
  ∀ k, V.mem k V.omega → stageRegular V (V.app L k) (V.app α k) ∧
    ∀ b, StageArrow V J V.empty k b → V.mem (V.app b β) (V.app α k)

theorem fixedOver.raiseDrop {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : frameCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (a : V.app L' V.empty = V.app H κ)
    (u : V.mem β κ) :
    ∃ χ y α, fixedMeasure V (V.app L' V.empty) D Z χ y ∧
      stageDrop V L' I J' U' α β ∧
      ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
        V.mem (V.app W k) (V.app b D) ∧
        V.app α k = V.app (V.app b y) (V.app W k) := by
  obtain ⟨χ,y,w,z⟩ := m.mark h v a u
  obtain ⟨α,t,e⟩ := d.frameSequence r c l q w tree
  have first := V.laws.infinity.1.1
  have root := c.placed.tree.root
  have p k b (kw : V.mem k V.omega) (s' : StageArrow V J' V.empty k b) :=
    d.frameAtNode r c l q w tree kw s'
  refine ⟨_,_,_,w,⟨t,?_⟩,fun _ _ kw s' => ⟨(p _ _ kw s').1,e _ _ kw s'⟩⟩
  intro k kw
  obtain ⟨b,s'⟩ := d.outer.arrow _ _ first kw (root _ kw)
  have bx : V.mem β (V.app L' V.empty) := by rw [a]; exact v.ordinals h.1.1 (at_top _ _) _ u
  have mark := z.shift (d.outer.admissible _ _ _ first kw (root _ kw) s')
    (d.outer.ranks _ first) (d.outer.ranks _ kw) bx w.graph
  have rw' := p _ _ kw s'
  have at' := mark _ _ (rw'.2.1.rank.2 _ rw'.1).2
  rw [e _ _ kw s']
  exact ⟨at'.2,fun j a' => (d.outer.unique _ _ _ _ s' a') ▸ at'.1⟩


end IU13B2.Dyadic.InternalTree.Loom
