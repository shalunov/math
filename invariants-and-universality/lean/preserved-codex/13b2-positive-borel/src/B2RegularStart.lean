import B2RegularSegmentsBoth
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
theorem stageCollapse.first (h : Inaccessible V κ) (v : levels V κ H)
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
  exact (stageRegular.base h v o.1 o.2 big z l').stageChart p.2.2 u.2.2
    (chartCount.subset e.1 (tx _ u.1)) t


end IU13B2.Dyadic.InternalTree.Loom
