import B2OwnIndexOverlap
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


def shiftHit (V : ZFCModel.{0}) (U i t : V.obj) :=
  ∃ y, V.mem y U ∧ ∃ f, V.mem f U ∧ shiftGraph V i t y f

theorem markTower.collect (h : markTower V κ B F X) (r : V.mem i κ) (v : V.mem a κ)
    (p : ∀ t, V.mem t a → shiftHit V X i t) :
    ∃ j U, V.mem j κ ∧ V.atPair F j U ∧ V.mem i U ∧ V.mem a U ∧
      ∀ t, V.mem t a → ∃ y, V.mem y U ∧ V.mem (V.ordered t y) U ∧ ∃ f, V.mem f U ∧
        shiftGraph V i t y f := by
  obtain ⟨R,q⟩ := V.relate a κ (push F (V.env i)) (fun s =>
    ∃ U, V.atPair (s 2) (s 1) U ∧ ∃ y, V.mem y U ∧ V.atPair U (s 0) y ∧
      ∃ f, V.mem f U ∧ shiftGraph V (s 3) (s 0) y f) (by
        unfold shiftGraph shiftRow
        sets16410)
  change V.Rel a κ R (fun t d => ∃ U, V.atPair F d U ∧ ∃ y, V.mem y U ∧ V.atPair U t y ∧
      ∃ f, V.mem f U ∧ shiftGraph V i t y f) at q
  have o := h.regular.1.1
  obtain ⟨m,l,c⟩ := select q (by
    intro t u
    obtain ⟨y,z,f,w,e⟩ := p _ u
    obtain ⟨j,U,b,d,g,k⟩ := h.two (h.ordered (h.ordIn (o.1 _ v _ u)) z) w
    have a := sharp_marked_stage_transitive (ord_mem o b) (h.stable b d)
    exact ⟨j,b,U,d,y,(sharp_ambient_ordered_mem_fields a g).2,g,f,k,e⟩)
  obtain ⟨j,b,d⟩ := h.bound v l
  obtain ⟨n,U,y,w,ir,ar⟩ := h.two (h.ordIn r) (h.ordIn v)
  have g : ∃ z, V.mem z κ ∧ (n = z ∨ V.mem n z) ∧ (j = z ∨ V.mem j z) := by
    rcases o.2.2 _ _ y b with e|e|e
    · exact ⟨j,b,.inl e,.inl rfl⟩
    · exact ⟨j,b,.inr e,.inl rfl⟩
    exact ⟨n,y,.inl rfl,.inr e⟩
  obtain ⟨z,e,s,t⟩ := g
  have up := h.widen y w e (h.atStage e) s
  refine ⟨z,_,e,h.atStage e,up _ ir,up _ ar,?_⟩
  intro x r'
  obtain ⟨W,a',v',f',q',g',m',l'⟩ := c _ r'
  have v := d _ r'
  have less : V.mem (V.app m x) z := t.elim (fun b => b ▸ v) (fun b => o.2.1 _ e _ b _ v)
  have gt := h.widen (l.2 _ r').1 a' e (h.atStage e) (.inr less)
  exact ⟨_,gt _ f',gt _ q',_,gt _ m',l'⟩

end IU13B2.Dyadic.InternalTree.Loom
