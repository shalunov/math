import B2OwnBoardRelation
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


def boardStart (V : ZFCModel.{0}) :=
  boardPoint V V.empty V.empty V.empty V.empty V.empty V.empty

structure letterBoard (V : ZFCModel.{0}) (δ P S₁ S₂ d Q T E : V.obj) : Prop where
  tr : V.isTrans P
  base : chartBase V P
  turns : ∀ x, V.mem x T ↔ V.mem x P ∧ ¬∃ y, x = V.ordered (V.succ V.empty) y
  edges : V.Rel P P E (boardAction V δ V.empty (V.succ V.empty)
    (V.succ (V.succ V.empty)) S₁ S₂ d Q)

theorem letterBoard.make (h : V.isTrans P) (b : chartBase V P) (δ S₁ S₂ d Q : V.obj) :
    ∃ T E, letterBoard V δ P S₁ S₂ d Q T E := by
  obtain ⟨T,t⟩ := V.cut P (V.env (V.succ V.empty))
    (fun s => ¬ ∃ y, s 0 = V.ordered (s 1) y) (by sets16410)
  obtain ⟨E,e⟩ := V.relate P P
    (push δ (push V.empty (push (V.succ V.empty) (push (V.succ (V.succ V.empty))
      (push S₁ (push S₂ (push d (V.env Q))))))))
    (fun s => boardAction V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (boardAction.code V 5 6 7 8 9 10 11 12 0 1)
  exact ⟨T,E,h,b,t,e⟩

theorem letterBoard.start (h : letterBoard V δ P S₁ S₂ d Q T E) :
    V.mem (boardStart V) P := by
  have z := h.tr _ h.base.omega _ V.laws.infinity.1.1
  exact boardPoint.member (h.base.insert.pairs h.tr h.base.omega) z z z z z z

theorem letterBoard.plans (h : letterBoard V δ P S₁ S₂ d Q T E) :
    (∃ G K F A f, openPlan V P T E (boardStart V) G K F A f) ∨
    (∃ G A f, closedPlan V P T E (boardStart V) G A f) :=
  legal_plans h.start

end IU13B2.Dyadic.InternalTree.Loom
