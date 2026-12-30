import B2RegularRaised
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



theorem frameCopy.regularDrop (c : frameCopy V L I J U F P A T f π R)
    (m : V.mem α A) (u : V.mem (V.sUnion U) A) (b : V.mem β A) (br : V.mem β (V.app L V.empty))
    (d : stageDrop V L I J U α β) :
    stageDrop V (V.app f L) (V.app f I) (V.app f J) (V.app f U) (V.app f α) (V.app f β) ∧
    V.app π (V.app f β) = β ∧
    ∀ n, V.mem n V.omega → V.app (V.app R n) (V.app (V.app f α) n) = V.app α n := by
  obtain ⟨z,w⟩ := c.collapseDrop m u d.1
  have a := c.placed
  have h := a.hull
  have e := V.laws.infinity.1.1
  have k := c.root.read h b br (a.nodes e)
  refine ⟨⟨z,?_⟩,k,w⟩
  intro n nw
  have emb := (c.elementary nw).2
  have tx := a.diag.ranks _ nw
  have ty := a.tree.diagram.ranks _ nw
  have val := (z.2.1 _ nw).1
  have p := stageRegular.shift emb tx ty val
  rw [w _ nw] at p
  refine ⟨p.mpr (d.2 _ nw).1,?_⟩
  intro i r
  obtain ⟨j,y,rfl,s'⟩ := h.arrowAt a.arrows e nw r
  have l := (a.tree.diagram.admissible _ _ _ e nw (a.tree.root _ nw) s').1
  rw [h.eval (a.nodes e) (a.nodes nw) y l b br,(h.naturals m u d.1.1).2 _ nw]
  exact (h.c.reflects (h.entry l y b br) (h.entry d.1.1 m (h.nats _ nw) nw)).mpr
    ((d.2 _ nw).2 _ s')


end IU13B2.Dyadic.InternalTree.Loom
