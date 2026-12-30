import B2ShiftWellDefined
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

/-- An actual two-map copy of a first move a. The short map of w
    acts on functions. The long map of w acts on the extender. -/
structure highCopy
    (a : localMove V δ W H κ ℓ θ R Y j (V.app W η))
    (w : localMove V δ W Z' κ' ℓ' θ' R' Y' σ (V.app W η))
    (b : localMove V δ W H κ ℓ θ R Y j w.T) (τ : V.obj) : Prop where
  compare : splitCopy a b w.f σ τ
  different : V.mem (V.app w.f κ') (V.app σ κ')
  moved : V.mem κ' (V.app w.f κ')
  region : ∀ x, V.mem x (V.app W κ') → V.app w.f x = x ∧ V.app σ x = x
  support : ∀ x, V.mem x ℓ → V.mem x a.T ∧ V.mem x b.T ∧ V.app τ x = V.app σ x
  image : V.app σ a.I = b.I ∧ V.app σ a.K = b.K ∧
    V.app σ a.E₁ = b.E₁ ∧ V.app σ a.E₂ = b.E₂
  tests : ∀ g s g' s', V.mem (V.ordered g s) a.W₀ → V.mem (V.ordered g' s') a.W₀ →
    ∀ bit, ShortExtenderRead V (V.app σ a.E₂) (V.ordered (V.app w.f g) (V.app σ s))
      (V.ordered (V.app w.f g') (V.app σ s')) bit ↔
        ShortExtenderRead V a.E₂ (V.ordered g s) (V.ordered g' s') bit

theorem localMove.copyHigh
    (a : localMove V δ W H κ ℓ θ R Y j (V.app W η))
    (w : localMove V δ W Z' κ' ℓ' θ' R' Y' σ (V.app W η))
    (b : localMove V δ W H κ ℓ θ R Y j w.T)
    (e : Inaccessible V η) (ed : V.mem η δ) (ke : V.mem κ' η) (lk : V.mem ℓ κ') :
    ∃ τ, highCopy a w b τ := by
  obtain ⟨p,i,k,t,v⟩ := a.inputAt w e ed ke lk
  obtain ⟨τ,c⟩ := p.copy b
  have h := w.issuer
  have old := h.v.ordinals h.h.1.1 (below_top ed)
  have u := old _ ke
  have j₀ := w.jumps u
  obtain ⟨bi,bk,bt,bv⟩ := a.sameExtender b
  refine ⟨τ,c,w.short_lt_long u,j₀.2.2.1,w.separateFix ed ke,?_,
    ⟨i.trans bi.symm,k.trans bk.symm,t.trans bt.symm,v.trans bv.symm⟩,?_⟩
  · have ko := (ord_mem h.h.1.1 h.kδ).1
    have low := ko _ lk _ a.issuer.kell
    have r := c.support w.step (old _ (e.1.1.1 _ ke _ low))
      (fun x hx => j₀.1 x (ko _ low _ hx))
    intro x xl
    rw [h.fixed _ (ko _ lk _ xl)]
    exact r _ xl
  intro g s g' s' u v₁ bit
  rw [v.trans bv.symm]
  exact c.readBoth _ _ _ _ u v₁ bit

end IU13B2.Dyadic.InternalTree.Loom
