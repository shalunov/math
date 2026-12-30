import B2OwnSliceLift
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


def roomProgram (V : ZFCModel.{0}) (κ H β P B X : V.obj) (s : Nat → V.obj) (K : V.obj)
    (tests : List Formula) (ops : List V.obj) :=
  (∀ R ∈ ops, V.Map R P (V.app H κ)) ∧ ∀ A J U N Z F T π L,
    realizedWords V κ H β A J U N Z F T π L ops →
    ∃ Y t, wordSlice V J U Z F T π X Y ∧ constantTerms V U N Z F π t s ∧
      markedRoom V B Y s K ∧ ∀ φ ∈ tests, termCorrect V κ J U Z F π X Y φ

theorem markedRoom.plan (d : markedRoom V B X s K)
    (h : Inaccessible V κ) (v : levels V κ H)
    (u : V.sub X (V.app H κ)) (l : ∀ i, V.mem (s i) (V.app H β))
    (p : V.Product (V.app H κ) (V.app H κ) P) (tests : List Formula) :
    ∃ ops, roomProgram V κ H β P B X s K tests ops := by
  obtain ⟨φ,f⟩ := roomClosed.form
  obtain ⟨ops,m,g⟩ := sliceProgram.make (κ := κ) u d.domain.mark p (rankOrdered h v)
    (φ :: sharpEMCondensationProbe :: tests)
  refine ⟨ops,m,?_⟩
  intro A J U N Z F T π L r
  choose t e using fun i => r.constants (s i) (l i)
  have c : constantTerms V U N Z F π t s := e
  obtain ⟨Y,i,b⟩ := g _ _ _ _ _ _ _ _ r.towordStretch r.action
  obtain ⟨a,j⟩ := c.lift r.towordStretch i d.domain.slots
  have y := i.transitive r.towordStretch d.domain.tr
  have cl := (f V Y y s a).mp ((j φ (b _ (by simp))).mp
    ((f V X d.domain.tr s d.domain.slots).mpr d.closed))
  exact ⟨Y,t,i,c,markedRoom.build d.grammar y a cl ((j _ (b _ (by simp))).mp d.probe),
    fun ψ h => b ψ (by simp [h])⟩

end IU13B2.Dyadic.InternalTree.Loom
