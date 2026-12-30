import B2OwnInspectPosition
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


theorem inspection.ordinal (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t) (d : V.mem i κ) :
    V.Ordinal (shiftPoint V π L i) := r.letters.ordinal r.towordStretch d

theorem inspection.point (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t) (d : V.mem i κ) :
    V.mem (shiftPoint V π L i) Y ∧ V.mem V.omega (shiftPoint V π L i) ∧
    V.mem γ (shiftPoint V π L i) := by
  have v := (r.ordinal d).1 _ (r.high _ d).2.1
  exact ⟨(r.high _ d).1,v _ r.lettersLow,v _ r.aboveMark⟩

theorem inspection.site (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t) (d : V.mem i κ)
    (l : relativeLast V (sharpMarkedDefBase V B) (shiftPoint V π L i) W) :
    V.mem V.empty W ∧ W ≠ V.empty ∧ V.sub W Y := by
  obtain ⟨u,ω,g⟩ := r.point d
  have o := r.ordinal d
  have k := (sharp_actual_em_history_mark r.mark o g l).2.2.1 _ (o.1 _ ω _ V.laws.infinity.1.1)
  have y := r.new
  have e := (sharp_actual_em_probe_level y.grammar y.domain.tr y.domain.slots y.probe o u l).1
  exact ⟨k,fun a => no_self_at _ (a ▸ k),y.domain.tr _ e⟩

theorem sampleView.lower (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (b : V.mem i D) : ∃ W, relativeLast V (sharpMarkedDefBase V B) (V.app R i) W ∧
      V.mem V.empty W ∧ W ≠ V.empty ∧ V.Ordinal (V.app R i) := by
  have u := (p.place.map.2 i b).1
  have o := ord_mem p.run.ord (p.run.sub _ u)
  obtain ⟨z,w,_⟩ := p.run.agreement.above _ u
  obtain ⟨U,e,_,_,h,_⟩ := sharp_actual_em_history_level p.run.mark o (o.1 _ z _ p.run.aboveMark)
  have k := h _ (o.1 _ w _ V.laws.infinity.1.1)
  exact ⟨_,e,k,fun a => no_self_at _ (a ▸ k),o⟩

end IU13B2.Dyadic.InternalTree.Loom
