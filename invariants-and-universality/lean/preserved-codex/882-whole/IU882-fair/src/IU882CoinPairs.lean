import IU882CoinOpen
import IU882CoinCounting
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

/-- Both orders of the literal countable tape coordinates. -/
structure Pairing (M : Model.{u}) where
  put : Real M → Real M → Real M
  left : Real M → Real M
  right : Real M → Real M
  form : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M},
    RV A x → RV A y → RV A (fun t => put (x t) (y t))
  first : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M},
    RV A x → RV A (fun t => left (x t))
  near : ∀ {x y a b : Real M} {n}, Agree x a n → Agree y b n →
    Agree (put x y) (put a b) (ev n)
  recover : ∀ {x y t : Real M} {n}, Agree (put x y) t (ev n) →
    Agree x (left t) n ∧ Agree y (right t) n

def forward (M : Model.{u}) : Pairing M where
  put := join
  left := evenPart
  right := oddPart
  form := RV.join
  first := Baire.dEven
  near := pair_agree
  recover := by
    intro x y t n h
    have a := even_agree h
    rwa [(Baire.parts x y).1,(Baire.parts x y).2] at a

def backward (M : Model.{u}) : Pairing M where
  put x y := join y x
  left := oddPart
  right := evenPart
  form := fun x y => RV.join y x
  first := Baire.dOdd
  near := fun a b => pair_agree b a
  recover := by
    intro x y t n h
    have a := (even_agree h).symm
    rwa [(Baire.parts y x).1,(Baire.parts y x).2] at a

namespace Pairing

variable (g : Pairing M)
def sectionAt (B : Real M) (k n : N M) (x y : Real M) :=
  stage B k (ev n) (g.put x y)

theorem region (B : Real M) (k n : N M) (x : Real M) : Region M (g.sectionAt B k n x) :=
  fun d => stageD (RV.const _) (Num.const _) (Num.const _) (g.form (RV.const _) d)

theorem localY (B : Real M) (k n : N M) (x : Real M) :
    IU821FO.Local n (g.sectionAt B k n x) :=
  fun _ _ h => stageL _ _ _ _ _ (g.near (fun _ _ => rfl) h)

theorem up (B : Real M) (k : N M) (l : m ≤ n) (x y : Real M) :
    g.sectionAt B k m x y → g.sectionAt B k n x y :=
  stage_mono (ev_mono l) _

def heavy (B : Real M) (k j n : N M) (x : Real M) :=
  ¬stretch (size (g.sectionAt B k n x) n) j ≤ pow n

theorem formHeavy (B : Real M) (k j : N M) : ChoiceDef M (g.heavy B k j) := by
  intro Γ A i x a b
  apply D.neg
  apply Num.le _ (stretchD (Num.const _) a)
  apply stretchD _ (Num.const _)
  apply countD (P:=fun t => slice (g.sectionAt B k (i t) (x t)) (i t))
  apply D.exR
  let y := RV.view (V.last A.up)
  let v := Num.norm (V.last A)
  exact (v.up.eq (cylD y a.up.up)).and (stageD (RV.const _) (Num.const _)
    (a.add a).up.up (g.form b.up.up y))

theorem heavyR (B : Real M) (k j n : N M) : Region M (g.heavy B k j n) :=
  fun a => g.formHeavy B k j (Num.const _) a

theorem heavyL (B : Real M) (k j n : N M) : IU821FO.Local n (g.heavy B k j n) := by
  intro x y h d e
  apply d
  apply ll _ e
  apply stretch_mono
  apply size_mono (g.region _ _ _ _) (g.region _ _ _ _)
  intro a
  exact stageL _ _ _ _ _ (g.near h (fun _ _ => rfl))

theorem heavy_up (B : Real M) (k j : N M) (l : m ≤ n) (x : Real M) :
    g.heavy B k j m x → g.heavy B k j n x := by
  intro d e
  apply d
  apply scaled_down l (g.region _ _ _ _) (g.localY _ _ _ _)
  exact ll (stretch_mono _ (size_mono (g.region _ _ _ _) (g.region _ _ _ _)
    n (g.up B k l x))) e

end Pairing
end IU882.Coin
