import MartinLR.Weighted
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

/-- Every observer has a unique price table over all tapes from its
single increment program. The table is defined even at invalid indices. -/
def prices (X : Real M) (e : N M) (r : Real M) : Table M :=
  allocation (listed (verified (join X r) e))

theorem jointVerify {R : Γ → Real M} (v : RV A R) (s : Num A i) :
    D A (fun z => IU8114.Finite.Verified (R z) (i z)) := by
  have f := Joint.table_check (O:=blank M) ident.left ident.right
  have b := f.localPred ((cylD v s.lo).cp s)
  simp only [lo_cp,hi_cp] at b
  exact b.congr fun _ => (Joint.verified_local (agreeCyl (sample_mem _))).symm

theorem priceD {R : Γ → Real M} (X : Real M) (a : Num A i) (v : RV A R)
    (b : Num A j) (c : Num A k) :
    Num A (fun z => prices X (i z) (R z) (j z) (k z)) := by
  let l := Num.norm (V.last A)
  let h := Num.norm (V.last A.up)
  let r := Num.norm (V.last A.up.up)
  apply collectD (F:=fun z => units (listed (verified (join X (R z)) (i z))) (j z)) c
  apply tallyD (P:=fun z : Γ × M.obj => fun y =>
    listed (verified (join X (R z.1)) (i z.1)) (cp (j z.1) (cp (asN M z.2) y)))
    _ (powD l.s)
  apply D.exN
  exact (jointVerify ((RV.const X).join v.up.up.up) r).and (IU8114.Finite.rowD r
    a.up.up.up (b.up.up.up.cp (l.up.up.cp h.up)) (Num.const _))

theorem Observer.unique (a : Observer X L e) : prices X e = L := by
  funext r n t
  exact coded_value (a.semi r) (a.code r) n t

/-- Discard the null members of a definable sequence, without a
definability assumption on which programs are valid. -/
theorem discard_null (ad : AD M) {P : N M → Real M → Prop} (d : ChoiceDef M P) (l : N M) :
    Thin (fun x => ∃ i, (∀ k, Thin (P i) k) ∧ P i x) l := by
  have u : ChoiceDef M (fun i x => (∀ k, Thin (P i) k) ∧ P i x) := by
    intro Γ A i r a b
    apply D.and _ (d a b)
    apply D.allN
    apply D.exR
    exact IU821FO.costD d a.up.up (Num.norm (V.last A)).up (RV.view (V.last A.up))
  apply thin_sum ad u
  intro i
  by_cases h : ∀ k, Thin (P i) k
  · exact (h _).sub (fun _ z => z.2)
  exact empty_price (fun _ z => h z.1) _

end MartinLR.Weighted
