import B2OwnPackingOperations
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


def sliceProgram (V : ZFCModel.{0}) (κ W B P : V.obj) (tests : List Formula)
    (ops : List V.obj) :=
  (∀ R ∈ ops, V.Map R P W) ∧ ∀ J U N Z F A T π,
    wordStretch V κ J W U N Z F A T π →
    (∀ R ∈ ops, actsOnWords V κ W A R) →
    ∃ C, wordSlice V J U Z F T π B C ∧ ∀ φ ∈ tests, termCorrect V κ J U Z F π B C φ

theorem sliceProgram.make (u : V.sub B W) (d : V.mem b B) (p : V.Product W W P)
    (w : orderedClosed V W) (tests : List Formula) :
    ∃ ops, sliceProgram V κ W B P tests ops := by
  choose o h using fun φ => testOperators.make (κ := κ) u d p φ
  obtain ⟨R,m,r⟩ := wordRetract.make u d p
  obtain ⟨Q,k,q⟩ := wordPairer.make p w
  refine ⟨R :: Q :: tests.flatMap o,?_,?_⟩
  · intro x i
    simp only [List.mem_cons,List.mem_flatMap] at i
    rcases i with rfl|rfl|⟨φ,_,l⟩
    · exact m
    · exact k
    exact (h φ).1 x l
  intro J U N Z F A T π e a
  obtain ⟨C,c⟩ := e.slice (a _ (by simp)) r
  refine ⟨C,c,?_⟩
  intro φ i
  apply (h φ).2 _ _ _ _ _ _ _ _ _ _ e c q (a Q (by simp))
  intro y j
  exact a _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨φ,i,j⟩)))

end IU13B2.Dyadic.InternalTree.Loom
