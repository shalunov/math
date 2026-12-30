import B2OwnFormulaSharp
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


/-- Membership-language descriptions of an ordinal class from a bounded
mark and a set parameter. There is no prescribed choice of description. -/
def pointFormula (J : ∀ V : ZFCModel.{0}, V.obj → V.obj → V.obj → Prop) :=
  ∀ b w i : Nat, sharpEMUniform (fun V s => J V (s b) (s w) (s i))

/-- The good-indiscernibles version of a sharp, with all parameters
below each cut, the whole mark, and blocks of arbitrary ordinal length.
The describing formula and its set parameter may depend on the mark. -/
def markedIndiscernibles (V : ZFCModel.{0}) (B : V.obj) :=
  ∃ J, pointFormula J ∧ ∃ w, sharpEMTailTest V B (J V B w)

def everySetIndiscernibles (V : ZFCModel.{0}) :=
  ∀ x, (sharpEMBoundedMark V x ∧ markedIndiscernibles V x) ∨
    (¬sharpEMBoundedMark V x ∧ ∃ B, sharpEMCodes V B x ∧ markedIndiscernibles V B)

theorem everySetIndiscernibles.bounded :
    everySetIndiscernibles V ↔ ∀ B γ, V.Ordinal γ → V.sub B γ → markedIndiscernibles V B := by
  constructor
  · intro h B γ o b
    exact (h B).elim And.right (fun r => (r.1 ⟨_,o,b⟩).elim)
  intro h x
  by_cases a : sharpEMBoundedMark V x
  · obtain ⟨γ,o,b⟩ := a
    exact .inl ⟨⟨_,o,b⟩,h _ _ o b⟩
  obtain ⟨_,_,_,_,_,_,_,_,m⟩ := encode_root V x
  exact .inr ⟨a,_,sharp_actual_em_marked_codes m,h _ _ m.addresses.ord m.bounded⟩

theorem everySetIndiscernibles.columns (h : everySetIndiscernibles V) : internalColumns V := by
  intro B γ o b
  obtain ⟨_,_,_,t⟩ := bounded.mp h B γ o b
  exact ⟨_,t⟩

theorem everySetIndiscernibles.ofSilver
    (s : silverHolds V (silverEvery sharpEMTheta)) : everySetIndiscernibles V := by
  apply bounded.mpr
  intro B γ o b
  obtain ⟨_,_,t⟩ := silverTail s o b
  exact ⟨sharpEMWordPoint,sharp_actual_em_uniform_word_point,_,t⟩

end IU13B2.Dyadic.InternalTree.Loom
