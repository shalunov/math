import B2IssuerBasis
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
variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

/-- Postcomposition with an actual ambient comparison constructs
    the full rank graph and the pulled-back reading on old unary tests. -/
theorem issuedEdge.postCompose (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (m : V.Map f A T)
    (l : Elementary N₀ (ι.j a.Y) Y₁ c₁) (ty : N₀.isTrans Y₁) :
    ∃ p r, Elementary N₀ (ι.j (V.app a.R a.θ)) Y₁ p ∧
      N₀.isTrans (ι.j (V.app a.R a.θ)) ∧ N₀.sub (ι.j (V.app a.W a.δ)) (ι.j (V.app a.R a.θ)) ∧
      N₀.atPair p (ι.j A) (N₀.app c₁ (ι.j (V.app a.j A))) ∧
      (∀ x, V.mem x (V.app a.W a.δ) → N₀.app p (ι.j x) = N₀.app c₁ (ι.j (V.app a.j x))) ∧
      NominalOldReading ι a.ℓ a.I a.K a.E₁ p r Y₁ := by
  obtain ⟨p,e,k⟩ := actual_elementary_composition (actual_inclusion_elementary ι a.issuer.el) l
  have j := a.issuer
  have b := issuer_below j
  have w : ∀ x, V.mem x (V.app a.W a.δ) → N₀.app p (ι.j x) = N₀.app c₁ (ι.j (V.app a.j x)) := by
    intro x h
    have u := b _ h
    rw [k _ ((ι.mem _ _).mpr u),lift_app ι j.el.1 u]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v⟩ := actual_aligned_chosen j ta tt m a.edge
  obtain ⟨r,h⟩ := actual_aligned_relabel ι j ta tt m a.edge (p := p) l ty
    (fun _ q => w _ (rank_subset_mem j.v v.domain q))
  refine ⟨p,r,e,Rise.trans_image ι (j.r.trans j.θo (at_top _ _)),old_subset ι b,?_,w,h⟩
  rw [← w _ j.ax]
  exact (e.1.2 _ ((ι.mem _ _).mpr (b _ j.ax))).2


end IU13B2.Dyadic.InternalTree.Loom
