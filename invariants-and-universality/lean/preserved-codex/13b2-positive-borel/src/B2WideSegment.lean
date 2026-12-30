import B2WideExact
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
theorem stagePreparation.exactAt (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (nw : V.mem n V.omega)
    (y : levels V δ W) (o : V.Ordinal δ) (b : V.mem ℓ δ) (m : V.mem ℓ (V.app α n))
    (r : V.sub (V.app W ℓ) (V.app L n)) (t : V.mem ℓ A) (u : V.mem (V.app W ℓ) A) :
    V.mem (V.app W ℓ) (V.app D n) ∧ V.mem (V.app f (V.app W ℓ)) (V.app Q n) ∧
    stageLevel V (V.app (V.app f L) n) (V.app f ℓ) (V.app f (V.app W ℓ)) := by
  have c := s₃.collapsed.copy
  have p := c.placed
  have a := p.tree.diagram.ranks _ nw
  have d := p.tree.towers h v x nw
  have z := s₃.collapsed.original.1.2.1 _ nw
  have l := a _ z.1 _ m
  obtain ⟨C,ca,j,_,_,_⟩ := d _ l (ord_mem o b)
  obtain rfl' := j.agrees a r y o b
  rw [rfl'] at ca j
  obtain ⟨Z,_,_,_,b₀,q⟩ := d _ z.1 z.2
  have r₁ := s₃.full.2 _ nw
  have e := b₀ _ r₁.1 r₁.2.1
  have e' := q _ m _ ca j
  rw [← e] at e'
  refine ⟨e',(s₃.touch nw u).mpr e',?_⟩
  have n₁ := p.nodes nw
  have lx := (p.hull.c.reflects t n₁).mpr l
  have dx := (p.hull.c.reflects u n₁).mpr ca
  rw [← p.read nw] at lx dx
  apply (stageLevel.image (c.elementary nw).2 (s₃.collapsed.diagram.diagram.ranks _ nw) a lx dx).mpr
  rw [(c.nodes _ nw).read p.hull t l n₁,(c.nodes _ nw).read p.hull u ca n₁]
  exact j

end IU13B2.Dyadic.InternalTree.Loom
