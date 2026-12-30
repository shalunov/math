import B2OwnFormulaPin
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



def deskLetter (V : ZFCModel.{0}) (o X μ Y w : V.obj) :=
  ∃ η A, V.mem η w ∧ V.mem μ η ∧ deskLarge V o η ∧ V.mem A X ∧
    stageLevel V X η A ∧ V.mem Y A

theorem deskLetter.form (V : ZFCModel.{0}) (o x u y w : Nat) :
    V.D (fun s => deskLetter V (s o) (s x) (s u) (s y) (s w)) := by
  unfold deskLetter
  repeat' first | apply deskLarge.form | apply stageLevel.form | apply ZFCModel.D.atom | apply ZFCModel.D.both | apply ZFCModel.D.some

def deskOdd (V : ZFCModel.{0}) (o T i L j f μ Y W Z w : V.obj) :=
  ∃ A B p q, V.atPair i L A ∧ V.atPair i j B ∧ p = V.ordered μ Y ∧
    q = V.ordered f p ∧ V.atPair A q B ∧ V.atPair Y W Z ∧ deskLetter V o T μ Y w

theorem deskOdd.form (V : ZFCModel.{0}) (o t i l j f u y p q w : Nat) :
    V.D (fun s => deskOdd V (s o) (s t) (s i) (s l) (s j) (s f) (s u) (s y) (s p) (s q) (s w)) := by
  unfold deskOdd
  repeat' first | apply deskLetter.form | apply ZFCModel.D.orderedEq | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem deskLetter.read :
    deskLetter V V.omega X μ Y w ↔ letterSpace V X μ Y Y w := by
  unfold deskLetter letterSpace
  simp only [deskLarge.read,and_self]

theorem deskOdd.read (m : V.Map i D T) (a : V.mem L D) (b : V.mem j D) :
    deskOdd V V.omega T i L j f μ Y W Z w ↔ oddRecord V T i L j f μ Y W Z w := by
  unfold deskOdd
  simp only [deskLetter.read]
  constructor
  · rintro ⟨A,B,_,_,l,u,rfl,rfl,z,v⟩
    exact ⟨by rwa [map_at m l,map_at m u],v⟩
  exact fun h => ⟨_,_,_,_,(m.2 _ a).2,(m.2 _ b).2,rfl,rfl,h⟩

end IU13B2.Dyadic.InternalTree.Loom
