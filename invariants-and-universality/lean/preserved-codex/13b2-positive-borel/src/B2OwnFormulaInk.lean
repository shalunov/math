import B2OwnFormulaTrace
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



def deskAdd (V : ZFCModel.{0}) (R n a T : V.obj) :=
  ∃ b, b = V.ordered n a ∧ ∀ x, V.mem x T ↔ V.mem x R ∨ x = b

theorem deskAdd.form (V : ZFCModel.{0}) (r n a t : Nat) :
    V.D (fun s => deskAdd V (s r) (s n) (s a) (s t)) := by
  unfold deskAdd
  sets16410

theorem deskAdd.read : deskAdd V R n a T ↔ T = recordAdd V R n a := by
  constructor
  · rintro ⟨_,rfl,e⟩
    exact V.laws.ext _ _ (fun x => (e _).trans (V.adjoin_iff _ _ _).symm)
  rintro rfl
  exact ⟨_,rfl,V.adjoin_iff _ _⟩

def deskInk (V : ZFCModel.{0}) (o δ n x y θ R n' x' y' R' l w a : V.obj) :=
  n' = V.succ n ∧ MatchesWord V x x' n ∧ V.sub x' n' ∧ MatchesWord V y y' n ∧
  V.sub y' n' ∧ deskAdd V R n a R' ∧ V.mem l o ∧ V.sub l n ∧ V.mem θ w ∧ V.mem w δ

theorem deskInk.form (V : ZFCModel.{0}) (o d n x y t r b u v h l w a : Nat) :
    V.D (fun s => deskInk V (s o) (s d) (s n) (s x) (s y) (s t) (s r) (s b) (s u) (s v) (s h) (s l) (s w) (s a)) := by
  unfold deskInk MatchesWord
  repeat' first | apply deskAdd.form | apply ZFCModel.D.atom | apply ZFCModel.D.succEq | apply ZFCModel.D.sub | apply ZFCModel.D.both | apply ZFCModel.D.iff | apply ZFCModel.D.imp | apply ZFCModel.D.every

theorem deskInk.read :
    deskInk V V.omega δ n x y θ R m u v T ℓ w a ↔
    m = V.succ n ∧ inkStep V n x u ∧ inkStep V n y v ∧ T = recordAdd V R n a ∧
      V.mem ℓ V.omega ∧ V.sub ℓ n ∧ V.mem θ w ∧ V.mem w δ := by
  unfold deskInk inkStep
  rw [deskAdd.read]
  apply and_congr_right
  rintro rfl
  simp only [and_assoc]

end IU13B2.Dyadic.InternalTree.Loom
