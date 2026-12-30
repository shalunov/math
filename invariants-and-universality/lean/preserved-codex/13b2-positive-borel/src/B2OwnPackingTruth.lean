import B2OwnPackingField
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


def fieldCount : Formula → Nat
  | .bot => 0
  | .eq i j | .mem i j => max i j + 1
  | .imp p q => max (fieldCount p) (fieldCount q)
  | .all p => fieldCount p

def stackedTruth (V : ZFCModel.{0}) (X : V.obj) : Formula → V.obj → Prop
  | .bot, _ => False
  | .eq i j, z => ∃ a, fieldAt V i z a ∧ fieldAt V j z a
  | .mem i j, z => ∃ a b, fieldAt V i z a ∧ fieldAt V j z b ∧ V.mem a b
  | .imp p q, z => stackedTruth V X p z → stackedTruth V X q z
  | .all p, z => ∀ x, V.mem x X → ∀ t, t = V.ordered x z → stackedTruth V X p t

theorem stackedTruth.read {n : Nat} (p : Formula) (a : fieldCount p ≤ n)
    (l : stacked V s n z) :
    stackedTruth V X p z ↔ sharpClassSat V.mem (fun x => V.mem x X) s p := by
  induction p generalizing s n z with
  | bot => rfl
  | eq i j =>
    simp only [fieldCount] at a
    simp only [stackedTruth,sharpClassSat,l.field (show i < n by omega),
      l.field (show j < n by omega)]
    exact ⟨fun ⟨_,a,b⟩ => a.symm.trans b,fun e => ⟨_,rfl,e⟩⟩
  | mem i j =>
    simp only [fieldCount] at a
    simp only [stackedTruth,sharpClassSat,l.field (show i < n by omega),
      l.field (show j < n by omega)]
    exact ⟨fun ⟨_,_,a,b,t⟩ => a ▸ b ▸ t,fun e => ⟨_,_,rfl,rfl,e⟩⟩
  | imp p q ih jh =>
    simp only [fieldCount] at a
    simp only [stackedTruth,sharpClassSat,ih (by omega : fieldCount p ≤ n) l,
      jh (by omega : fieldCount q ≤ n) l]
  | all p ih =>
    simp only [fieldCount] at a
    simp only [stackedTruth,sharpClassSat]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    have b : stacked V (push x s) (n+1) (V.ordered x z) := ⟨_,rfl,l⟩
    exact ⟨fun e => (ih (by omega) b).mp (e _ rfl),fun e _ d => d.symm ▸ (ih (by omega) b).mpr e⟩

end IU13B2.Dyadic.InternalTree.Loom
