import B2SectionHistoryAcross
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


variable {C C' W₀ W₁ : V.obj} {s₁ : returnData V}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V (V.app H ν) Q D R W I J k m j X Y u v₀ c e)
include s₃ st in
theorem stagePreparation.excludeAt
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (l₀ : s₁.base C μ ℓ) (cm : V.mem C X) (cm' : V.mem s₁.B Y) (im : V.mem s₁.I Y)
    (em : V.mem η X) (oη : V.Ordinal η) (we : widthGuard V X V.omega η) (le : stageLevel V X η C)
    (img : V.app j (V.app c C) = V.app e s₁.B)
    (labels : V.mem (V.app e s₁.I) A)
    (d : NominalSpan V (V.app L k) (V.app L (V.succ m)) j (V.app e s₁.I))
    (vn : V.mem ν κ) (r₁ : V.mem V.omega ν) (r₂ : V.Cofinality ν ν)
    (mx : V.mem ν μ) (me : V.mem μ η)
    (ww : Inaccessible V (V.app e ℓ)) (bn : V.mem (V.app e ℓ) (V.app α (V.succ m)))
    (om : V.mem E (V.app L m)) (lm : stageLevel V (V.app L m) (V.app e ℓ) E)
    (on₀ : V.mem E (V.app L (V.succ m))) (ln : stageLevel V (V.app L (V.succ m)) (V.app e ℓ) E)
    (wh : V.atPair W m E)
    (prior : ∀ Z, V.mem k m → V.atPair W k Z → V.mem (V.app c C) Z ∧ V.isTrans Z)
    (g : V.mem s₁.f Y) (r : ∀ z, V.mem z (V.app c C) → V.atPair (V.app e s₁.f) z (V.app j z)) :
    False := by
  have a := st.restriction cm prior g l₀.bridge.arrow.1 cm' r
  obtain ⟨_,_,_,_,z,y,s,b,_,l,_⟩ := s₃.compressedStep h v x o bw st.earlier
    (V.laws.infinity.1.2 _ st.index) st.index st.pred.1 st.arrow st.first st.second
    l₀ cm cm' im em oη we le img labels d vn r₁ r₂ mx st.left st.right me ww bn om lm on₀ ln a
  apply st.blocked _ _ _ _ y b s wh
  rw [← z]
  exact l.lag st.second s

end IU13B2.Dyadic.InternalTree.Loom
