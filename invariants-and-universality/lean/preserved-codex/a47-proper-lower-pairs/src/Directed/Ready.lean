import Directed.Masks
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


namespace Design
variable {d : Design M} {I D₀ : M.obj}

def Prepared (d : Design M) (Q : Real M) (I D₀ : M.obj) (R Z : Real M) (i : N M) :=
  ∀ k, Inverse.ready Q (entry M I i) (rowMask M D₀ i (ev k)) (leftAt (d.batch I R Z i) k) ∧
    Inverse.ready Q (entry M I i) (rowMask M D₀ i (S (ev k))) (d.rightAt (d.batch I R Z i) k)

theorem preparedD (d : Design M) (Q : Real M) (I D₀ : M.obj) (R : Real M)
    (a : Num A p) (b : RV A x) : D A (fun z => d.Prepared Q I D₀ R (x z) (p z)) := by
  apply D.allN
  let k := Num.norm (V.last A)
  let m := entryD (V.const D₀) a.up
  let t := entryD (V.const I) a.up
  let u := RV.const (A:=A.up) (Program.readout R d.bits)
  let c := Program.readoutD b.up (Num.const d.bits)
  let w := Program.readoutD (t.join (u.join c)) (Num.const d.main)
  exact (readyAtD Q t (shareD (fstD m) (sndD m) (k.add k)) (t.join (permD u c k))).and
    (readyAtD Q t (shareD (fstD m) (sndD m) (k.add k).s) (t.join (permD u w k)))

/-- The masks are fixed before the draw. Each individual null-set
argument is made at an original position, before any thinning. -/
theorem prepared (ad : AD M) (p : Plans J Q I D₀ n)
    (v : ∀ i, i < n → d.Marginals (entry M I i) R) :
    AE (fun Z => ∀ i, i < n → d.Prepared Q I D₀ R Z i) := by
  apply all_fair ad
  · exact fun i x => (i.lt (Num.const n)).imp (d.preparedD Q I D₀ R i x)
  intro i
  by_cases h : i < n
  · have a : AE (fun Z => d.Prepared Q I D₀ R Z i) := by
      apply all_fair ad
      · intro Γ A k x w y
        let u := RV.const (A:=A) (Program.readout R d.bits)
        let c := Program.readoutD y (Num.const d.bits)
        let b := RV.const (A:=A) (entry M I i)
        let s := RV.const (A:=A) (entry M D₀ i)
        let z := Program.readoutD (b.join (u.join c)) (Num.const d.main)
        exact (readyD Q _ (shareD (fstD s) (sndD s) (w.add w)) (b.join (permD u c w))).and
          (readyD Q _ (shareD (fstD s) (sndD s) (w.add w).s) (b.join (permD u z w)))
      exact fun k => (ready_marginal (p i h) ((v i h).1 k) (ev k)).both
        (ready_marginal (p i h) ((v i h).2 k) (S (ev k)))
    exact a.mono fun _ t _ => t
  exact certain fun _ e => (h e).elim
end Design

end Directed
