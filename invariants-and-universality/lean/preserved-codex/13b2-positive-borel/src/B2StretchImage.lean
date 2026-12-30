import B2ProjectionCut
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

/-- Read membership on every row below the same issued strength. -/
theorem typeColumn.stretch (p : typeColumn V H κ U) (s : V.sub H (V.app W δ))
    (g : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (a : V.mem β ℓ) (b : V.mem x (V.app W ℓ)) :
    V.atPair (V.app j U) β x ↔ V.atPair H β x := by
  have r := g.r
  have o := g.θo
  have t := o.1 _ g.δθ _ g.ellδ
  have l := below_top t
  have c := below_top (o.1 _ g.δθ _
    (inaccessible_no_last_rank g.h _ (inaccessible_no_last_rank g.h _
      (inaccessible_no_last_rank g.h _ g.ellδ))))
  have ld := below_top g.ellδ
  have ord := r.ordinals o l _ a
  rw [← r.agree g.v o (below_top g.δθ) ld] at b
  rw [← r.agree g.v o (below_top g.δθ) (at_top _ _)] at s
  have hx := (r.2 _ (at_top _ _) H).mpr ⟨δ,g.δθ,s⟩
  have ux := (r.2 _ (at_top _ _) U).mpr ⟨δ,g.δθ,fun _ v => s _ (p.1 _ v)⟩
  have kx := r.ordinals o (at_top _ _) _ (o.1 _ g.δθ _ g.kδ)
  have tx := r.trans o (at_top _ _)
  have cl : V.mem ℓ (supportCutoff ℓ) := below_top (below_top (at_top _ _))
  have inside : V.sub (V.app R ℓ) Y := fun _ y => g.inside _ (r.mono o c cl _ y)
  have jo := g.el.map_ordinal g.ty kx (ord_mem g.h.1.1 g.kδ)
  have low := jo.1 _ (jo.1 _ g.jump _ cl) _ a
  exact (p.image g.el tx g.ty hx kx ux (inside _ ord) (inside _ b) low).trans
    (g.agree _ (ordered_in_cutoff r o c ord b)).symm

theorem typeColumn.same (p : typeColumn V H κ U) (s : V.sub H (V.app W δ))
    (g : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (t : typeColumn V H τ T) (a : V.mem τ ℓ) (b : V.mem x (V.app W ℓ))
    (c : V.mem β τ ∨ β = τ) :
    V.atPair (V.app j U) β x ↔ V.atPair T β x := by
  have l := c.elim ((ord_mem g.h.1.1 g.ellδ).1 _ a _) (fun r => r.symm ▸ a)
  exact (p.stretch s g l b).trans
    (Iff.trans ⟨fun v => ⟨c,v⟩,And.right⟩ (t.2 _ _).symm)

end IU13B2.Dyadic.InternalTree.Loom
