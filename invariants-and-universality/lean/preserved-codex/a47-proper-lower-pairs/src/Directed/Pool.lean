import Directed.Draw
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


variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {f₀ : Γ → M.obj} {O : Real M}

def Pool (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P B : Real M) (j : N M) (R T : Real M) (n : N M) (I : M.obj) :=
  0 < n ∧ n ≤ w₀ j ∧
  (∀ i, i < n → inFiber J B (join P R) T (entry M I i)) ∧
  CoversAt (μ R) j (unionClass F I n)

theorem poolD {q₀ : Γ → N M} (g : DegreeMap J) (q : Coded F) (s : Sampler μ) (w : Inside w₀)
    (P B : Real M) (j : Num A p) (r : RV A x) (t : RV A y)
    (n : Num A q₀) (a : IU823FO.V A f₀) :
    D A (fun z => Pool J F μ w₀ P B (p z) (x z) (y z) (q₀ z) (f₀ z)) := by
  apply ((Num.const 0).lt n).and
  apply (n.le ((FnV.fixed w).call j)).and
  apply D.and _ (q.covers s r j n a)
  apply D.allN
  let i := Num.norm (V.last A)
  let b := entryD a.up i
  let l := (RV.const P).join r.up
  exact (i.lt n.up).imp ((D.TLe (RV.const B) b).and
    (((g.1.graph b).eq (V.degree l)).and ((V.degree (b.join l)).eq (V.degree t.up))))

/-- A list in a common *old* fiber with a single observation estimate.
There are no rows, ordered edges, pair properties or priors here. -/
def Initial (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P B : Real M) (j : N M) (R T : Real M) :=
  ∃ n I, Pool J F μ w₀ P B j R T n I

theorem initialD (g : DegreeMap J) (q : Coded F) (s : Sampler μ) (w : Inside w₀)
    (P B : Real M) : Precision (Initial J F μ w₀ P B) := by
  intro Γ A j r t l a b
  apply D.exN
  apply D.ex
  exact poolD g q s w P B l.up.up a.up.up b.up.up (Num.norm (V.last A)).up (V.last _)

namespace Design
variable {d : Design M}

/-- Existential projection of the internal input list and a single
chart draw. Only the final upper is fixed. -/
def Reached (d : Design M) (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P B Q : Real M) (j : N M) (R O : Real M) :=
  ∃ T n I D₀ Z, Pool J F μ w₀ P B j R T n I ∧
    degree (join T (Program.readout Z d.bits)) = degree O ∧
    ∀ i, i < n → d.Visit J F Q (entry M I i) (entry M D₀ i) R Z

theorem reachedD (d : Design M) (g : DegreeMap J) (q : Coded F)
    (s : Sampler μ) (w : Inside w₀) (P B Q : Real M) :
    Precision (d.Reached J F μ w₀ P B Q) := by
  intro Γ A j r o l a b
  apply D.exR
  apply D.exN
  apply D.ex
  apply D.ex
  apply D.exR
  let t := (RV.view (V.last A)).up.up.up.up
  let k := (Num.norm (V.last A.up)).up.up.up
  let u := (V.last A.up.up).up.up
  let m := (V.last A.up.up.up).up
  let z := RV.view (V.last A.up.up.up.up)
  let v := a.up.up.up.up.up
  apply (poolD g q s w P B l.up.up.up.up.up v t k u).and
  apply ((V.degree (t.join (Program.readoutD z (Num.const d.bits)))).eq (V.degree b.up.up.up.up.up)).and
  apply D.allN
  let i := Num.norm (V.last A.up.up.up.up.up)
  exact (i.lt k.up).imp (d.visitD g q Q (entryD u.up i) (entryD m.up i) v.up z.up)

theorem reached_closed (d : Design M) (J : Real M → M.obj) (F : Obs M)
    (μ : Real M → Real M → Real M) (w₀ : Fn M) (P B Q : Real M) (j : N M) :
    degreeClosed (d.Reached J F μ w₀ P B Q j) := by
  rintro r x y e ⟨T,n,I,D₀,Z,u,a,g⟩
  exact ⟨T,n,I,D₀,Z,u,a.trans e,g⟩
end Design

end Directed
