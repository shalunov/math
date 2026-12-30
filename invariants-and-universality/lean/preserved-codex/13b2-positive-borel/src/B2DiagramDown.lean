import B2DiagramCollapse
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



theorem frameCopy.collapseDrop (c : frameCopy V L I J U F P A T f π R)
    (m : V.mem α A) (u : V.mem (V.sUnion U) A) (d : fixedDrop V L I J U α) :
    fixedDrop V (V.app f L) (V.app f I) (V.app f J) (V.app f U) (V.app f α) ∧
    ∀ n, V.mem n V.omega → V.app (V.app R n) (V.app (V.app f α) n) = V.app α n := by
  have a := c.placed
  have h := a.hull
  have v := h.naturals m u d.1
  have b i (iw : V.mem i V.omega) := h.entry d.1 m (h.nats _ iw) iw
  have e i (iw : V.mem i V.omega) :
      V.mem (V.app (V.app f α) i) (V.app (V.app f L) i) ∧ V.Ordinal (V.app (V.app f α) i) := by
    rw [a.read iw,v.2 _ iw]
    exact ⟨(h.c.reflects (b _ iw) (a.nodes iw)).mpr (d.2.1 _ iw).1,
      h.ordinalImage (b _ iw) (d.2.1 _ iw).2⟩
  refine ⟨⟨⟨v.1.1,fun i iw => ⟨(V.laws.union_spec _ _).mpr
    ⟨_,(a.collapsed.levels.2 _ iw).1,(e _ iw).1⟩,(v.1.2 _ iw).2⟩⟩,e,?_⟩,?_⟩
  · intro i k j iw kw ik z
    obtain ⟨g,w,rfl,s'⟩ := h.arrowAt a.arrows iw kw z
    have ik' := (h.order a.order iw kw).mp ik
    have l := (a.tree.diagram.admissible _ _ _ iw kw (.inr ik') s').1
    rw [v.2 _ kw,v.2 _ iw,h.eval (a.nodes iw) (a.nodes kw) w l (b _ iw) (d.2.1 _ iw).1]
    exact (h.c.reflects (b _ kw) (h.entry l w (b _ iw) (d.2.1 _ iw).1)).mpr
      (d.2.2 _ _ _ iw kw ik' s')
  intro i iw
  rw [v.2 _ iw]
  exact (c.nodes _ iw).read h (b _ iw) (d.2.1 _ iw).1 (a.nodes iw)


end IU13B2.Dyadic.InternalTree.Loom
