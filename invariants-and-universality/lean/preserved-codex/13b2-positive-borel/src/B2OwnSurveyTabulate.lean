import B2OwnSliceRead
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


def roomAnswer (V : ZFCModel.{0}) (X : V.obj) (s : Nat → V.obj) (i c a : V.obj) :=
  sharpClassSat V.mem (fun z => V.mem z X) (push (V.ordered c a) (push i s)) roomRead

def roomTable (V : ZFCModel.{0}) (κ W X : V.obj) (s : Nat → V.obj) (R : V.obj) :=
  V.Rel W κ R (fun x i =>
    sharpClassSat V.mem (fun z => V.mem z X) (push x (push i s)) roomRead)

theorem stacked.make (V : ZFCModel.{0}) (s : Nat → V.obj) (n : Nat) :
    ∃ z, stacked V s n z := by
  induction n generalizing s with
  | zero => exact ⟨V.empty,True.intro⟩
  | succ n ih =>
    obtain ⟨x,t⟩ := ih (fun i => s (i+1))
    exact ⟨_,x,rfl,t⟩

theorem roomTable.make (V : ZFCModel.{0}) (κ W X : V.obj) (s : Nat → V.obj) :
    ∃ R, roomTable V κ W X s R := by
  unfold roomTable
  generalize roomRead = φ
  let n := fieldCount φ
  obtain ⟨t,b⟩ := stacked.make V s n
  obtain ⟨R,r⟩ := V.relate W κ (push t (V.env X))
    (fun v => ∃ p q, p = V.ordered (v 1) (v 2) ∧ q = V.ordered (v 0) p ∧
      stackedTruth V (v 3) φ q)
    (by repeat' first | apply stackedTruth.definable | apply ZFCModel.D.both |
      apply ZFCModel.D.some | sets16410)
  refine ⟨R,r.1,?_⟩
  intro x i a y
  refine (r.2 _ _ a y).trans ?_
  have g : stacked V (push x (push i s)) (n+2) (V.ordered x (V.ordered i t)) :=
    ⟨_,rfl,_,rfl,b⟩
  refine Iff.trans ?_ (stackedTruth.read φ (Nat.le_add_right _ 2) g)
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
