import Directed.MaskOperator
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

/-- Semidecision of one output bit. There is no totality check on a
wrong child. Only successful votes are enumerated. -/
def answer (m : N M) (r : Op M) (n k : N M) (table X : Real M) :=
  (n = 0 ∧ zeroQuery k X) ∨ (n ≠ 0 ∧
    five m ≤ tally (fun j =>
      bit (readRow table (pred n) (childPair r j X)) k = 1) (eight m))

theorem answer_test (m : N M) (r : Op M) {T U : N M → Real M → Real M}
    (h : Produces T) (v : Produces U) (u : Computes (Null M) a) (l : Computes (Null M) b) :
    Test (fun i x => answer m r (a i) (b i) (T i x) (U i x)) := by
  have z := Check.eq u (kon 0)
  apply Test.either ((test_check z).both (zero_query v l))
  apply (test_check z.neg).both
  let L := fun i j x => bit (readRow (T i x) (pred (a i)) (childPair r j (U i x))) (b i) = 1
  apply Test.vote (F:=L) _ (kon _) (kon _)
  have w := child_pair r (v.pre ident.left) ident.right
  exact ((h.pre ident.left).read (u.ap ident.left).prev w).get ident (l.ap ident.left)

theorem table_exists (m : N M) (r : Op M) :
    ∃ p : Op M, ∀ n t k, bit (Listing.fixed p) (triple n t k) = 1 ↔
      answer m r n k (Listing.fixed p) (Listing.record t) := by
  obtain ⟨p,h⟩ := answer_test m r (produces_input M)
    ((produces_record M).pre ident.right.left) ident.left ident.right.right
  refine ⟨p,fun n t k => ?_⟩
  have v := h (triple n t k) (Listing.fixed p)
  rw [←run_spec,run_fixed] at v
  simpa only [triple,lo_cp,hi_cp] using v.symm

theorem full_table (m : N M) (r : Op M) :
    ∃ p : Op M, ∀ n k X, bit (readRow (Listing.fixed p) n X) k = 1 ↔
      answer m r n k (Listing.fixed p) X := by
  obtain ⟨p,h⟩ := table_exists m r
  refine ⟨p,fun n k X => ?_⟩
  obtain ⟨q,l⟩ := answer_test m r (produces_fixed p) (produces_input M) (kon n) ident
  have u (Y : Real M) : answer m r n k (Listing.fixed p) Y ↔ bit (Listing.run q Y) k = 1 :=
    (l k Y).trans (run_spec _ _ _).symm
  rw [readRow_spec,Query,u,finite_run]
  simp only [h,u]

def Solves (m : N M) (r p : Op M) :=
  (∀ k X, bit (applyAt p 0 X) k = 1 ↔ zeroQuery k X) ∧
  (∀ n k X, bit (applyAt p (S n) X) k = 1 ↔
    five m ≤ tally (fun s => bit (applyAt p n (childPair r s X)) k = 1) (eight m))

theorem decoder (m : N M) (r : Op M) : ∃ p : Op M, Solves m r p := by
  obtain ⟨p,h⟩ := full_table m r
  obtain ⟨q,b⟩ := (produces_fixed p).read ident (produces_input M)
  have v (w : N M) (x : Real M) : applyAt q w x = readRow (Listing.fixed p) w x := by
    apply Real.by_mem
    intro k
    rw [←bit_one,←bit_one,apply_bit,run_spec]
    simpa only [lo_cp,hi_cp] using (b (cp w k) x).symm
  refine ⟨q,fun k X => ?_,fun n k X => ?_⟩
  · rw [v,h]
    simp only [answer,ne_eq,not_true_eq_false,false_and,true_and,or_false]
  rw [v,h]
  simp only [answer,ne_eq,sn,false_and,not_false_eq_true,true_and,false_or,pred_s,v]

end MaskRead

end Directed
