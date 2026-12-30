import B2FixedTreeTarget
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

/-- The node is in the image of one fixed tree. The larger embedding acts on the
    target itself, and on its elements restricts to the prescribed stage arrow. -/
theorem chartRoster.shiftedMember (r : chartRoster V L I J f E π R W)
    (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (kw : V.mem k V.omega) (j₁ : StageArrow V J V.empty k j)
    (e : Elementary V X Y b) (tx : V.isTrans X) (ty : V.isTrans Y)
    (qx : V.mem (V.app L V.empty) X)
    (target : V.app b (V.app L V.empty) = V.app L k)
    (restrict : ∀ i, V.mem i (V.app L V.empty) → V.app b i = V.app j i)
    (dx : V.mem D X)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x) :
    V.mem (V.app W k) (V.app b D) := by
  obtain ⟨h,px,z⟩ := c.fixedTarget l q e tx ty qx dx tree
  have y := (e.1.2 _ qx).1
  rw [target] at h y
  apply (h _ (ty _ y _ (r.members c l q kw))).mpr
  obtain ⟨_,_,_,_,j',ρ,Q,_,_,_,_,j₂,p,u,_,v,_⟩ := r.2 _ kw
  have d := c.placed.tree
  have w := V.laws.infinity.1.1
  have a := d.orig.admissible _ _ _ w kw (d.root _ kw) j₁
  rw [← d.orig.unique _ _ _ _ j₁ j₂] at p
  rw [← map_at d.levels u] at v
  apply fixedOnPairs v
  intro i y r₁
  obtain ⟨t,z₁,z₂⟩ := (p i y).mp r₁
  have t' := pair_domain c.rootMap.1 z₁
  have b₁ := e.atPair tx ty px z₁
  rw [z _ t'.1,restrict _ t'.2,map_at a.1 z₂] at b₁
  exact b₁

end IU13B2.Dyadic.InternalTree.Loom
