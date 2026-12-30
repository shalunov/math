import B2FoldTruthPosition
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


variable {c₁' : returnData V} {g₀ n₂ R₀ p' : V.obj}

def returnData.dropped (s : returnData V) (X T' i' A k w f u D Y Q π Z₃ : V.obj) :=
  ∃ T i W p, (s.lower f u).edge X A k (lowered V f u w) T i W p ∧
    smallTransfer V T (lowered V f u w) Y ∧
    (∃ j, Elementary V D (V.app i D) j ∧
        (∀ x, V.mem x D → V.app j x = V.app i x) ∧
        V.isTrans (V.app i D) ∧ V.app j A = lowered V f u s.B ∧
        (∀ x, V.mem x A → V.app j x = V.app (lowered V f u s.f) x) ∧
        V.sub (lowered V f u w) (V.app j k) ∧ smallTransfer V (V.app i D) (lowered V f u w) Y) ∧
    successivePosition V X T T' i i' f π u s.B D Q Z₃ Y w

theorem stagePreparation.joinReturn
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V σ) (v : levels V σ H) (x : V.app L V.empty = V.app H σ)
    (b : Inaccessible V β) (y : levels V δ W) (o : V.Ordinal δ) (sd : V.mem σ δ)
    (t : V.mem η σ) (a : V.mem k η)
    (nw : V.mem n V.omega)
    (d : c₁'.base (V.app W η) k w) (e₁ : V.mem w β) (hw : Inaccessible V w)
    (g : ∀ z ∈ c₁'.values w, V.mem z A)
    (s₂ : c₁'.edge (V.app L V.empty) (V.app W η) k w (V.app L n) i' W' p')
    (cnt : c₁'.counted (V.app L V.empty) (V.app L n) i' (V.app W η) k w f u (V.app D V.empty) Y
      (V.app Q n) (V.app R n) (V.app D n)) :
    c₁'.dropped (V.app L V.empty) (V.app L n) i' (V.app W η) k w f u (V.app D V.empty) Y
      (V.app Q n) (V.app R n) (V.app D n) := by
  obtain ⟨T₀,i₀,W₀,p₀,ed,sm,re,c⟩ := cnt
  have m := s₃.collapsed.copy.placed
  have qm := (s₃.small.2 _ nw).1
  rw [m.read nw] at qm
  have ax := (s₃.collapsed.original.1.2.1 _ nw)
  have base := y.agree v o (below_top sd) (below_top t)
  have eh : V.mem η (V.app L V.empty) := x.symm ▸ v.ordinals h.1.1 (at_top _ _) _ t
  have ah : V.mem (V.app W η) (V.app L V.empty) := by rw [x,base]; exact column_level v t
  have ao : stageLevel V (V.app L V.empty) η (V.app W η) := by
    rw [x,base]; exact stageLevel.rank h v t
  have a₀ := s₂.1.arrow
  have a₁' := s₂.1.target
  have bw : stageLevel V (V.app L n) (V.app i' η) c₁'.B := by
    rw [s₂.2.image]; exact (stageLevel.image a₀ s₂.1.trans a₁' eh ah).mp ao
  have bm : V.mem c₁'.B (V.app L n) := by rw [s₂.2.image]; exact (a₀.1.2 _ ah).1
  have kl := y.ordinals o (below_top (o.1 _ sd _ t)) _ a
  have wb := lowCopy.width d kl
  have op := a₀.map_ordinal a₁' eh (ord_mem h.1.1 t)
  have wk : V.mem w (V.app i' η) := by
    have j₀ := s₂.2.restriction _ kl
    have ke := (a₀.mem_iff (s₂.1.trans _ ah _ kl) eh).mpr a
    rw [← j₀] at ke
    rcases V.ord_compare hw.1.1 op with sub|w₀
    · exact (not_self (s₂.2.jump _ (sub _ ke))).elim
    exact w₀
  exact ⟨_,_,_,_,ed,sm,re,c.advance h v x ed.1.arrow ed.1.target a₀ a₁'
    (s₃.full.2 _ V.laws.infinity.1.1).1 (s₃.full.2 _ nw).2.1 ax.1 ax.2 hw
    (s₃.aboveWidth nw b.1.1 e₁) (s₃.collapsed.copy.nodes _ nw) m.hull qm (m.nodes nw)
    (g _ (by simp [returnData.values,lowData])) (g _ (by simp [returnData.values,lowData]))
    s₂.2.target bm wb bw (a₀.1.2 _ eh).1 op wk sm⟩

end IU13B2.Dyadic.InternalTree.Loom
