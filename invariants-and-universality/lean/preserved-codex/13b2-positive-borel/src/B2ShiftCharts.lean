import B2ShiftDiagram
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

/-- Realize Diagram 3 with the two elementary maps on the original
    rank. The second graph is the restriction of the actual long
    issuer, so its image of the extender is defined on both tables. -/
theorem highCopy.charts
    {a : localMove V δ W H κ ℓ θ R Y j (V.app W η)}
    {w : localMove V δ W Z' κ' ℓ' θ' R' Y' σ (V.app W η)}
    {b : localMove V δ W H κ ℓ θ R Y j w.T}
    (c : highCopy a w b τ) (ed : V.mem η δ) (ke : V.mem κ' η) (lk : V.mem ℓ κ') :
    ∃ r, Elementary V (V.app W η) (V.app σ (V.app W η)) r ∧ V.sub r σ ∧
      V.mem (V.app w.f κ') (V.app r κ') ∧
      (∀ x, V.mem x (V.app W κ') → V.app w.f x = V.app r x) ∧
      V.app r a.E₁ = b.E₁ ∧ V.app r a.E₂ = b.E₂ ∧
      (∀ x, V.mem x ℓ → V.mem x a.T ∧ V.mem x b.T ∧ V.app τ x = V.app r x) ∧
      splitCopy a b w.f r τ := by
  obtain ⟨r,el,sub,_⟩ := w.root
  have h := w.issuer
  have big : Inaccessible V κ' := w.issue.inaccessible
  obtain ⟨D,v⟩ := h.v.restrict h.h.1.1 h.kδ
  obtain ⟨_,iv,ev,tv⟩ := a.lowTables v big lk
  have u := h.v.agree v h.h.1.1 (below_top h.kδ) (at_top _ _)
  have inc := h.v.mono h.h.1.1 (below_top ed) ke
  have eq x (m : V.mem x (V.app W η)) : V.app r x = V.app σ x :=
    (map_at h.el.1 (sub _ (el.1.2 _ m).2)).symm
  have z := h.v.ordinals h.h.1.1 (below_top ed)
  rw [← u] at iv ev tv
  refine ⟨r,el,sub,?_,?_,(eq _ (inc _ ev)).trans c.image.2.2.1,
    (eq _ (inc _ tv)).trans c.image.2.2.2,?_,c.compare.elementary,c.compare.square,?_,c.compare.factors⟩
  · rw [eq _ (z _ ke)]
    exact c.different
  · intro x m
    have q := c.region _ m
    rw [eq _ (inc _ m),q.1,q.2]
  · intro x xl
    rw [eq _ (z _ ((ord_mem h.h.1.1 h.kδ).1 _ lk _ xl |> fun m => (ord_mem h.h.1.1 ed).1 _ ke _ m))]
    exact c.support _ xl
  intro g s gs
  have t := c.compare.reps _ _ gs
  rw [eq _ (a.before _ (inc _ iv) _ t.2.1)]
  exact t

end IU13B2.Dyadic.InternalTree.Loom
