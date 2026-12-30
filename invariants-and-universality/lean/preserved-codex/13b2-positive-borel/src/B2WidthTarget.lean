import B2WidthLevels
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


theorem RankSets.NominalIssuer.reaches (a : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (e : A = V.app W η) (k : V.mem κ η) (d : V.mem η δ) :
    V.sub (V.app W ℓ) (V.app j A) := by
  subst A
  have z : V.mem (supportCutoff ℓ) δ := inaccessible_no_last_rank a.h _
    (inaccessible_no_last_rank a.h _ (inaccessible_no_last_rank a.h _ a.ellδ))
  have l : V.mem ℓ (supportCutoff ℓ) := (V.mem_succ _ _).mpr (.inl
    ((V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inr rfl)))))
  have sub := issuer_below a
  have h := a.h.1.1
  have t := a.r.trans a.θo (at_top _ _)
  have u := sub _ (a.v.ordinals h (at_top _ _) _ d)
  have o := a.el.map_ordinal a.ty u (ord_mem h d)
  have k' := (a.el.mem_iff (sub _ (a.v.ordinals h (at_top _ _) _ a.kδ)) u).mpr k
  have b := o.1 _ k' _ ((ord_mem o k').1 _ a.jump _ l)
  have w := (stageLevel.image a.el t a.ty u (sub _ a.ax)).mp
    (stageLevel.inLarger a.h a.v d sub)
  intro x m
  apply w.insideRank o b a.ty a.v h a.ellδ _ _ m
  apply a.inside
  rw [a.r.agree a.v a.θo (below_top a.δθ) (below_top z)]
  exact a.v.mono h (below_top z) l _ m

end IU13B2.Dyadic.InternalTree.Loom
