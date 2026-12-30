import B2ChartExtension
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


/-- Literal extension by the shifted earlier node, provided the earlier
    model contains the indicated objects. The collapse is countable in V.
    For this use it must be countable *in the earlier model* as well. -/
theorem chartRoster.shift (r : chartRoster V L I J f E π R W)
    (c : chartCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j)
    (wx : V.mem V.omega (V.app L k)) (tx : V.mem T (V.app L k))
    (rx : V.mem ρ (V.app L k)) (m : V.Map ρ V.omega T) (u : V.Onto ρ V.omega T)
    (sx : V.mem (V.app W k) (V.app L k)) :
    ActualAttemptExtends V (V.app W ℓ) (V.app j (V.app W k)) := by
  have o := c.placed.tree.orig
  have a := o.ranks _ kw
  have b := o.ranks _ lw
  have h := o.admissible _ _ _ kw lw (.inr kl) j₁
  obtain ⟨d,z⟩ := chartCountableFixed h a b wx tx rx m u c.placed.hull.c.transitive
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,x,_⟩ := r.2 _ kw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := r.2 _ lw
  exact (r.coherent c e kw lw kl j₁).shift e x y h a b wx tx d z sx

theorem chartCopy.enumerateCollapse (c : chartCopy V L I J U F P A T f π R) :
    ∃ ρ, V.Map ρ V.omega T ∧ V.Onto ρ V.omega T :=
  V.onto_of_small c.placed.hull.c.count
    ⟨_,(c.placed.hull.c.maps.1.2 _ c.placed.hull.c.hull.nat).1⟩


end IU13B2.Dyadic.InternalTree.Loom
