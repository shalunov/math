import B2ReturnAttempt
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


/-- Same issuer tables for a simultaneous family of earlier rank cuts.
    Only the owner has to contain the labels and the tables. -/
structure returnCut (V : ZFCModel.{0}) (A k ℓ i I K E F W q B f L g : V.obj) : Prop where
  source : V.isTrans A
  target : V.isTrans B
  arrow : Elementary V A B f
  image : B = V.app i A
  restriction : ∀ x, V.mem x A → V.app f x = V.app i x
  fixes : ∀ x, V.mem x k → V.app f x = x
  jump : V.sub ℓ (V.app f k)
  span : NominalSpan V A B f I
  classes : subtreeQuotient V A B f I K E F L g
  included : V.sub L W
  agrees : ∀ x, V.mem x L → V.app g x = V.app q x

def returnSystem (V : ZFCModel.{0}) (Q k ℓ : V.obj) :=
  ∃ T i I K Z R E F W q, subtreeCarrier V Q T i k ℓ I K Z R E F W q ∧
    ∀ η H, Inaccessible V η → levels V η H → V.mem k η → V.mem (V.app H η) Q →
      ∃ B f L g, returnCut V (V.app H η) k ℓ i I K E F W q B f L g

theorem returnSlice.system (u : returnSlice V X Q k ℓ T i I K E F W q)
    (c : subtreeCarrier V Q T i k ℓ I K Z R E F W q) :
    returnSystem V Q k ℓ := by
  refine ⟨_,_,_,_,_,_,_,_,_,_,c,?_⟩
  intro η H h v p m
  have low := tuplesLow v h p (fun z => (c.owns.tuples z).mp)
  have tr := v.trans h.1.1 (at_top _ _)
  have a := v.ordinals h.1.1 (at_top _ _) _ p
  obtain ⟨B,_,f,_,L,_,g,_,e,b,s,l,r⟩ := u _ m tr a low (returnClosed.rank h v low _)
  have y := (map_at c.arrow.1 e.1).symm
  have act : ∀ x, V.mem x (V.app H η) → V.app f x = V.app i x := by
    intro x z
    exact (map_at c.arrow.1 (e.2.2.2.1 _ _ (e.2.2.1.2 _ z).2)).symm
  obtain ⟨f',d,w⟩ := fixedRestrict c.arrow c.trans c.target m
  rw [← y] at d
  have el : Elementary V (V.app H η) B f := by
    have eq := V.map_ext d.1 e.2.2.1 (fun _ t => (w _ t).trans (act _ t).symm)
    exact eq ▸ d
  refine ⟨_,_,_,_,tr,e.2.1,el,y,act,fun _ z => map_at el.1 (e.2.2.2.2.1 _ z),
    by rw [act _ a]; exact c.jump,(subtreeRead.iff el.1).mp s,b,l,?_⟩
  intro z t
  exact (map_at c.classes.map (r _ _ (b.map.2 _ t).2)).symm

end IU13B2.Dyadic.InternalTree.Loom
