import B2JointMark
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

theorem issuer_under_top (g : NominalIssuer V δ W Z κ ℓ θ A R Y j)
    (h : V.sub X (V.app W δ)) : V.mem X (V.app R θ) := by
  rw [← g.r.agree g.v g.θo (below_top g.δθ) (at_top _ _)] at h
  exact (g.r.2 _ (at_top _ _) _).mpr ⟨δ,g.δθ,h⟩

theorem issuer_tagged (g : NominalIssuer V δ W Z κ ℓ θ A R Y j)
    (bound : V.sub Z (V.app W δ)) (h : V.sub H (V.app W δ))
    (n : V.mem i κ) (t : ∀ x, V.atPair Z i x ↔ V.mem x H)
    (q : V.mem x (V.app W ℓ)) : V.mem x H ↔ V.mem x (V.app j H) := by
  have o := g.θo
  have v := g.r
  have u := below_top (o.1 _ g.δθ _ g.ellδ)
  have c := below_top (o.1 _ g.δθ _
    (inaccessible_no_last_rank g.h _ (inaccessible_no_last_rank g.h _
      (inaccessible_no_last_rank g.h _ g.ellδ))))
  have a := v.ordinals o u _ ((ord_mem g.h.1.1 g.ellδ).1 _ g.kell _ n)
  rw [←v.agree g.v o (below_top g.δθ) (below_top g.ellδ)] at q
  have cl : V.mem ℓ (supportCutoff ℓ) := below_top (below_top (at_top _ _))
  have sl := v.mono o c cl
  have tx := v.trans o (at_top _ _)
  have k := g.agree _ (ordered_in_cutoff v o c a q)
  exact (t x).symm.trans (k.trans (image_tagged g.el tx g.ty (issuer_under_top g bound)
    (v.mono o (at_top _ _) (o.1 _ g.δθ _ g.ellδ) _ a) (issuer_under_top g h)
    (g.fixed _ n) t _ (g.inside _ (sl _ q))))

theorem tagged_column (g : NominalIssuer V δ W Z κ ℓ θ A R Y j)
    (bound : V.sub Z (V.app W δ)) (h : V.sub H (V.app W δ))
    (n : V.mem i κ) (t : ∀ x, V.atPair Z i x ↔ V.mem x H)
    (p : typeColumn V H κ T) (a : V.mem β ℓ)
    (q : V.mem (V.ordered β x) (V.app W ℓ)) :
    V.atPair (V.app j T) β x ↔ V.atPair H β x := by
  have kx := g.r.ordinals g.θo (at_top _ _) _ (g.θo.1 _ g.δθ _ g.kδ)
  have jo := g.el.map_ordinal g.ty kx (ord_mem g.h.1.1 g.kδ)
  have cl : V.mem ℓ (supportCutoff ℓ) := below_top (below_top (at_top _ _))
  have low := jo.1 _ (jo.1 _ g.jump _ cl) _ a
  have c := below_top (g.θo.1 _ g.δθ _
    (inaccessible_no_last_rank g.h _ (inaccessible_no_last_rank g.h _
      (inaccessible_no_last_rank g.h _ g.ellδ))))
  have yt : V.mem (V.ordered β x) Y := by
    rw [← g.r.agree g.v g.θo (below_top g.δθ) (below_top g.ellδ)] at q
    exact g.inside _ (g.r.mono g.θo c cl _ q)
  have xp : V.mem x Y :=
    g.ty _ (g.ty _ yt _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
      ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have tp := issuer_under_top g (X := T) (fun _ l => h _ (p.1 _ l))
  exact (p.image g.el (g.r.trans g.θo (at_top _ _)) g.ty (issuer_under_top g h)
    kx tp (g.ty _ (g.el.1.2 _ kx).1 _ low) xp low).trans (issuer_tagged g bound h n t q).symm

end IU13B2.Dyadic.InternalTree.Loom
