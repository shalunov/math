import B2InsideActual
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

/-- For a further rank cut we use the very same collapse, with its
    hull recovered from the classes of predecessor functions. -/
theorem innerChild.comparison (c : innerChild a₁ D B q T f g₀) :
    innerComparison a₁ D B q T f g₀ := by
  have h := c.ground
  have a := h.stock.stock a₁ h.lists c.critical
  have s := c.classes
  have g : innerIso V a₁.T B T f :=
    ⟨⟨s.values,a₁.after,fun _ _ => s.pairs a h.lists h.pairs,s.hit a h.select⟩,
      c.map,c.onto,c.inj,c.target,c.mem⟩
  exact ⟨h,c.critical,a,s,g,c.labels,c.support,c.fixed,c.low,
    innerEmbedding.ofFull c.diag a₁.before c.target,c.reads⟩

theorem innerChild.onCut (c : innerChild a₁ D B q T f g₀)
    (u : innerSurround V A Q) (k : V.mem κ Q) (t : V.isTrans Q)
    (m : V.Map i Q (V.app g₀ Q)) (v : ∀ x, V.mem x Q → V.app i x = V.app g₀ x) :
    ∃ a₂ : localMove V δ W H κ ℓ θ R Y j Q, fixedSlice a₁ a₂ ∧
      ∃ L P π F, innerChild a₂ L P π (V.app g₀ Q) F i ∧
      ∀ x, V.mem x P → V.app F x = V.app f x := by
  obtain ⟨b,s⟩ := a₁.slice u.mem t ⟨_,k⟩
  obtain ⟨L,P,π,F,G',h,w⟩ := c.comparison.child s u k
  have eq : G' = i := by
    apply V.map_ext h.diag.1 m
    intro x p
    rw [h.reads _ p,w _ ((h.classes.holds u.inner.lists).1.2 _ p).1,
      s.acts _ p,← c.reads _ (a₁.before _ u.mem _ p),v _ p]
  exact ⟨_,s,L,P,π,F,eq ▸ h,w⟩

end IU13B2.Dyadic.InternalTree.Loom
