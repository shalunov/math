import B2OwnPackingTransfer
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


def testOperators (V : ZFCModel.{0}) (κ W B P : V.obj) (φ : Formula) (ops : List V.obj) :=
  (∀ R ∈ ops, V.Map R P W) ∧ ∀ J U N Z F A T π C Q,
    wordStretch V κ J W U N Z F A T π → wordSlice V J U Z F T π B C →
    wordPairer V Q → actsOnWords V κ W A Q →
    (∀ R ∈ ops, actsOnWords V κ W A R) → termCorrect V κ J U Z F π B C φ

theorem testOperators.make (u : V.sub B W) (d : V.mem b B) (p : V.Product W W P)
    (φ : Formula) : ∃ ops, testOperators V κ W B P φ ops := by
  induction φ with
  | bot =>
    refine ⟨[],by simp,?_⟩
    intro J U N Z F A T π C Q r c _ _ _ X H t s _ _ _
    exact Iff.rfl
  | eq i j =>
    refine ⟨[],by simp,?_⟩
    intro J U N Z F A T π C Q r c _ _ _ X H t s l _ a
    exact (r.equal _ _ _ _ _ _ l (a i) (a j)).symm
  | mem i j =>
    refine ⟨[],by simp,?_⟩
    intro J U N Z F A T π C Q r c _ _ _ X H t s l _ a
    exact (r.edge _ _ _ _ _ _ l (a i) (a j)).symm
  | imp φ ψ ih jh =>
    obtain ⟨o,m,h⟩ := ih
    obtain ⟨o',m',h'⟩ := jh
    refine ⟨o ++ o',fun _ i => (List.mem_append.mp i).elim (m _) (m' _),?_⟩
    intro J U N Z F A T π C Q r c v a g X H t s l k z
    exact imp_congr (h _ _ _ _ _ _ _ _ _ _ r c v a
      (fun _ b => g _ (List.mem_append_left o' b)) _ _ _ _ l k z)
      (h' _ _ _ _ _ _ _ _ _ _ r c v a
      (fun _ b => g _ (List.mem_append_right o b)) _ _ _ _ l k z)
  | all φ ih =>
    obtain ⟨o,m,h⟩ := ih
    obtain ⟨R,k,l⟩ := packedWitness.make u d p φ
    refine ⟨R :: o,?_,?_⟩
    · intro x i
      rcases List.mem_cons.mp i with rfl|e
      · exact k
      exact m _ e
    intro J U N Z F A T π C Q r c v a g
    exact (h _ _ _ _ _ _ _ _ _ _ r c v a (fun _ b => g _ (List.mem_cons_of_mem R b))).forall_
      r c a v (g R (by simp)) l

end IU13B2.Dyadic.InternalTree.Loom
