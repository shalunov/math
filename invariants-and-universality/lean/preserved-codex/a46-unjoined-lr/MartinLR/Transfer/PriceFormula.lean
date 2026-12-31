import MartinLR.Transfer.SheetFormula
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
namespace Numeric
variable {P : N M → Prop} {W V₀ : Γ → Fn M}

variable {K₀ : Real M}
variable {P' : Γ → Fn M → Prop}
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}

open RR.Internal.Rounding
def clop (n r : N M) (X : Real M) := look r (Cyl X n) = 1

theorem clopD (n : Num A I) (r : Num A H) (x : RV A R₂) :
    IU823FO.D A (fun z => clop (I z) (H z) (R₂ z)) :=
  (r.look (cylD x n)).eq (Num.const _)

theorem clopSizeD (n : Num A I) (r : Num A H) :
    Num A (fun z => IU821FO.size (clop (I z) (H z)) (I z)) := by
  apply IU821FO.countD (P:=fun z => IU821FO.slice (clop (I z) (H z)) (I z))
  apply IU823FO.D.exR
  let w := Num.norm (V.last A)
  let x := RV.view (V.last A.up)
  exact (w.up.eq (cylD x n.up.up)).and (clopD n.up.up r.up.up x)

theorem encode {P : Real M → Prop} (d : Region M P) (l : Local n P) :
    ∃ a, clop n a=P := by
  let F := fun x => if P x then (1:N M) else 0
  have m : Measured F := fun x => Num.cond (d x) (Num.const _) (Num.const _)
  have w : Window n F := by
    intro x y v
    unfold F
    rw [propext (show P x ↔ P y from ⟨l _ _ v,l _ _ (fun i b => (v _ b).symm)⟩)]
  obtain ⟨a,e⟩ := Register.coding m w
  refine ⟨a,?_⟩
  funext x
  apply propext
  change Register.observe n a x=1 ↔ P x
  rw [e]
  dsimp only [F]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (ne_of_lt (show (0:N M)<1 from next 0)) (by assumption)

theorem price_iff (P : Real M → Real M → Prop) :
    Inverse.Cost P 1 ↔ ∀ n a b, (∀ x y, P x y → clop n b y → clop n a x) →
      square (IU821FO.size (clop n b) n) ≤ stretch (stretch (IU821FO.size (clop n a) n) n) 1 := by
  have d (n a : N M) : Region M (clop n a) := fun x => clopD (Num.const n) (Num.const a) x
  have l (n a : N M) : Local n (clop n a) := by
    intro x y t p
    unfold clop at *
    rw [←cyl_eq t];exact p
  refine ⟨fun v n a b => v n _ _ (d n a) (l n a) (d n b) (l n b),?_⟩
  intro g n X Y xd xl yd yl
  obtain ⟨a,rfl⟩ := encode xd xl
  obtain ⟨b,rfl⟩ := encode yd yl
  exact g n a b

theorem costD (a : FnV A W) (f : FnV A V₀) :
    IU823FO.D A (fun z => Inverse.Cost (Sheet K (W z) (V₀ z)) 1) := by
  simp only [price_iff]
  let n := (Num.norm (V.last A)).up.up
  let r := (Num.norm (V.last A.up)).up
  let s := Num.norm (V.last A.up.up)
  let x := (RV.view (V.last A.up.up.up)).up
  let y := RV.view (V.last A.up.up.up.up)
  apply IU823FO.D.allN;apply IU823FO.D.allN;apply IU823FO.D.allN
  apply IU823FO.D.imp
  · apply IU823FO.D.allR;apply IU823FO.D.allR
    exact (sheetD (K:=K) a.up.up.up.up.up f.up.up.up.up.up x y).imp
      ((clopD n.up.up s.up.up y).imp (clopD n.up.up r.up.up x))
  let b := clopSizeD n s
  exact (Rounding.timesD b b).le (stretchD (stretchD (clopSizeD n r) n) (Num.const _))
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
