import B2InsideHit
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


abbrev innerTruth (V : ZFCModel.{0}) (X : V.obj) (φ : Formula) (s : Nat → V.obj) :=
  sharpClassSat V.mem (fun x => V.mem x X) s φ

def innerSlots (n : Nat) : Nat → Nat :=
  push 2 (fun i => if i < n then i+3 else if i = n then 1 else 0)

theorem innerUnpack (V : ZFCModel.{0}) (n : Nat) (φ : Formula) :
    ∃ ψ, ∀ X, V.isTrans X → ∀ s : Nat → V.obj, ∀ d y,
      (∀ i, i < n → V.mem (s i) X) → V.mem (V.ordered (s n) d) X → V.mem y X →
      (innerTruth V X ψ (push y (paramValue V n s (V.ordered (s n) d))) ↔
       innerTruth V X φ (push y (paramValue V (n+1) s d))) := by
  have p : relativeTicket V (fun X s => ∃ x z, s (n+1) = V.ordered x z ∧
      innerTruth V X φ (push z (push x s) ∘ innerSlots n)) := by
    apply relativeTicket.unpair
    refine ⟨sharpRename (innerSlots n) φ, ?_⟩
    intro U _ w _
    have g : push (w 0) (push (w 1) (fun i => w (i+1+1))) = w := by
      funext i
      match i with
      | 0 | 1 | _+2 => rfl
    rw [sharp_class_rename]
    simp only [g,innerTruth]
  obtain ⟨ψ,e⟩ := p
  refine ⟨ψ,?_⟩
  intro X a s d y u w v
  let t := push y (paramValue V n s (V.ordered (s n) d))
  have tx : ∀ i, V.mem (t i) X := by
    rintro (_|i)
    · exact v
    change V.mem (paramValue V n s (V.ordered (s n) d) i) X
    unfold paramValue; split
    · exact u i ‹_›
    exact w
  have eq : t (n+1) = V.ordered (s n) d := ite_eq_right (Nat.lt_irrefl n)
  have b : push d (push (s n) t) ∘ innerSlots n = push y (paramValue V (n+1) s d) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change push d (push (s n) t) (if i < n then i+3 else if i = n then 1 else 0) =
        paramValue V (n+1) s d i
      rcases Nat.lt_trichotomy i n with l|rfl|l
      · rw [ite_eq_left l,paramValue,ite_eq_left (by omega)]
        exact ite_eq_left l
      · rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl,paramValue,ite_eq_left (by omega)]; rfl
      rw [ite_eq_right (by omega),ite_eq_right (by omega),paramValue,ite_eq_right (by omega)]; rfl
  apply (e X a t tx).trans
  simp only [eq]
  constructor
  · rintro ⟨x,z,g,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) g
    rwa [b] at h
  exact fun h => ⟨_,_,rfl,by rwa [b]⟩

end IU13B2.Dyadic.InternalTree.Loom
