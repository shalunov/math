import Directed.TrialMatching
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 80000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

open Energy
variable {C₀ : Coins m}
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}

def arranged (h : Inside f) (k r : N M) (X Y : Real M) :=
  ∃ w : N M, Permutes k (IU823FO.look w) ∧
    ∀ i, i < k → promise h i (IU823FO.look w i) r X Y

theorem arrangedD (h : Inside f) (k : N M) (r : Num A p) (v : RV A x) (u : RV A y) :
    IU823FO.D A (fun z => arranged h k (p z) (x z) (y z)) := by
  apply IU823FO.D.exN
  let w := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  apply IU823FO.D.and (permutesD (A:=A.up) (π:=fun z => IU823FO.look (asN M z.2)) k (w.up.look i))
  apply IU823FO.D.allN
  exact (i.lt (Num.const k)).imp (promiseD h i (w.up.look i) r.up.up v.up.up u.up.up)

theorem arranged_more (h : Inside f) (u : r ≤ s) (e : arranged h k r X Y) :
    arranged h k s X Y :=
  let ⟨w,p,t⟩ := e
  ⟨w,p,fun i l => promise_mono _ u (t i l)⟩

theorem arrange {π : Fn M} (h : Inside f) (v : Inside π) (p : Permutes k π)
    (u : ∀ i, i < k → LimitedBill (trial h i X) (trial h (π i) Y)) :
    ∃ r, arranged h k r X Y := by
  have d : SeqDef M (fun r i => promise h i (π i) r X Y) :=
    fun r i => promiseD h i ((FnV.fixed v).call i) r (RV.const X) (RV.const Y)
  have o : ∀ i, i < k → ∃ r, promise h i (π i) r X Y := by
    intro i y
    obtain ⟨r,t⟩ := u i y
    exact ⟨r,t⟩
  obtain ⟨r,t⟩ := max_cover (G:=fun r i => promise h i (π i) r X Y) (k:=k) d (fun _ _ a _ => promise_mono h a) o
  have e (i) (l : i < k) : IU823FO.look (IU823FO.tab k π) i = π i := look_tab v l
  refine ⟨r,IU823FO.tab k π,permutes_congr (g:=IU823FO.look (IU823FO.tab k π)) p e,?_⟩
  intro i l
  rw [e i l]
  exact t i l

theorem arranged_bound (h : Inside f) (p : 0 < k) (a : arranged h k r X Y) (n : N M) :
    ∃ L, ∀ j, L ≤ j → ∀ d, 0 < d →
      d*d*energy h k d j n X Y ≤ k*k*(4*density f d j n*(r+1)) := by
  obtain ⟨w,t,b⟩ := a
  have v : SeqDef M (fun l i => due h i (IU823FO.look w i) r n l X Y) :=
    fun l i => dueD h i ((Num.const w).look i) (Num.const r) (Num.const n) l (RV.const X) (RV.const Y)
  obtain ⟨l,s⟩ := max_cover (G:=fun l i => due h i (IU823FO.look w i) r n l X Y) (k:=k) v
    (fun _ _ e _ y j u => y j (ll e u)) (fun i q => b i q n)
  exact ⟨l,fun j y d z => energy_close (π:=IU823FO.look w) (j:=j) (n:=n) (X:=X) (Y:=Y) (r:=r) h p z (look_in w) t.1 t.2.1 t.2.2 (fun i l => s i l j y)⟩

end Tensor


end Directed
