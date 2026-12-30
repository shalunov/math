import B2EarlierHeight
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


theorem earlierFilter.read (u : earlierFilter V δ P U)
    (g : NominalIssuer V δ W Z κ ℓ θ A R Y j)
    (bound : V.sub Z (V.app W δ)) (small : V.sub P (V.app W δ))
    (t : V.mem i κ) (mark : ∀ x, V.atPair Z i x ↔ V.mem x U)
    (w : V.mem μ ℓ) (q : V.mem (V.ordered μ N) (V.app W ℓ)) (r : V.atPair U μ N)
    (l : earlierWidths V δ κ F) : V.mem μ (V.app j F) := by
  have s : V.sub U (V.app W δ) := fun _ h => small _ ((u _).mp h).1
  have v := (issuer_tagged g bound s t mark q).mp r
  have h := issuer_under_top g s
  obtain ⟨_,k,x,_⟩ := issuer_bounded g bound
  have f := rank_subset_mem g.r k (fun y h => ((l y).mp h).1)
  have z : relativeTicket V (fun _ e => ∀ a b, V.atPair (e 0) a b →
      V.mem a (e 1) → V.mem a (e 2)) := by
    apply relativeTicket.eachEdge
    exact (relativeTicket.mem _ _ _).imp (relativeTicket.mem _ _ _)
  have p := innerEmbedding.ofFull g.el (g.r.trans g.θo (at_top _ _)) g.ty
  have y : ∀ a b, V.atPair (V.app j U) a b → V.mem a (V.app j κ) → V.mem a (V.app j F) :=
    (p.read z (push U (push κ (V.env F))) (by rintro (_|_|n); exact h; exact k; exact f)).mp (by
      intro a b h₀ t₀
      obtain ⟨_,d,e,y,law⟩ := (u _).mp h₀
      exact (l _).mpr ⟨t₀,(ordered_inj y).1.symm ▸ law⟩)
  exact y _ _ v (x _ w)

/-- Original legality and the chosen critical point in the image of
    the old set of strong ordinals, for the *same* issuer. -/
def earlierSaved (a : actualAlphabet V δ) (Q m κ μ N Z θ : V.obj) :=
  ∃ F ℓ R Y j, ∃ e : localMove V δ a.H Z κ ℓ θ R Y j F,
    shiftMount a Q m κ μ N Z θ F ℓ R Y j F e ∧
      ∀ C, earlierWidths V δ κ C → V.mem μ (V.app j C)

end IU13B2.Dyadic.InternalTree.Loom
