import RR.ModelQuery
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

structure Engine (M : Model.{u}) where
  enter : Op M
  leave : Op M
  count : N M
  need : N M

namespace Engine

variable (L : Engine M)

def child (w j : N M) (r x : Real M) :=
  applyAt L.leave (cp (lo (pred w)) j)
    (readRow r (hi (pred w)) (applyAt L.enter j x))

def answer (w k : N M) (r x : Real M) :=
  (w = 0 ∧ bit x k = 1) ∨
  (w ≠ 0 ∧ L.need ≤ tally (fun j => bit (L.child w j r x) k = 1) L.count)

theorem answer_test {R X : N M → Real M → Real M} (r : Produces R) (x : Produces X)
    (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Test (fun i y => L.answer (a i) (b i) (R i y) (X i y)) := by
  have z := Check.eq u (kon 0)
  apply Test.either ((test_check z).both (x.get ident v))
  apply (test_check z.neg).both
  let F := fun i j y => bit (L.child (a i) j (R i y) (X i y)) (b i) = 1
  apply Test.vote (F:=F) _ (kon L.count) (kon L.need)
  have h := (u.ap ident.left).prev
  have t := (x.pre ident.left).op L.enter ident.right
  have q := (r.pre ident.left).read h.right t
  exact (q.op L.leave (h.left.pair ident.right)).get ident (v.ap ident.left)

theorem table : ∃ p : Op M, ∀ (w t k : N M),
    bit (fixed p) (triple w t k) = 1 ↔ L.answer w k (fixed p) (record t) := by
  obtain ⟨p,g⟩ := L.answer_test (produces_input M) ((produces_record M).pre ident.right.left)
    ident.left ident.right.right
  refine ⟨p,fun w t k => ?_⟩
  have h := g (triple w t k) (fixed p)
  rw [←run_spec,run_fixed] at h
  simpa only [triple,lo_cp,hi_cp] using h.symm

theorem exact_row (p : Op M) (d : ∀ (w t k : N M),
    bit (fixed p) (triple w t k) = 1 ↔ L.answer w k (fixed p) (record t))
    (w k : N M) (x : Real M) :
    bit (readRow (fixed p) w x) k = 1 ↔ L.answer w k (fixed p) x := by
  obtain ⟨q,h⟩ := L.answer_test (produces_fixed p) (produces_input M) (kon w) ident
  have u (y : Real M) : L.answer w k (fixed p) y ↔ bit (run q y) k = 1 :=
    (h k y).trans (run_spec _ _ _).symm
  rw [readRow_spec,Query,u,finite_run]
  simp only [d,u]

def node (s w : N M) := S (cp s w)

def branch (p : Op M) (s w j : N M) (x : Real M) :=
  applyAt L.leave (cp s j) (applyAt p w (applyAt L.enter j x))

def Solves (p : Op M) := (∀ x, applyAt p 0 x = x) ∧
  ∀ s w k x, bit (applyAt p (node s w) x) k = 1 ↔
    L.need ≤ tally (fun j => bit (L.branch p s w j x) k = 1) L.count

theorem bank : ∃ p : Op M, L.Solves p := by
  obtain ⟨p,f⟩ := L.table
  obtain ⟨q,b⟩ := (produces_fixed p).read ident (produces_input M)
  have h (w : N M) (x : Real M) : applyAt q w x = readRow (fixed p) w x := by
    apply Real.by_mem
    intro k
    rw [←bit_one,←bit_one,apply_bit,run_spec]
    simpa only [lo_cp,hi_cp] using (b (cp w k) x).symm
  refine ⟨q,fun x => Real.by_mem fun k => ?_,fun s w k x => ?_⟩
  · rw [←bit_one,←bit_one,h,L.exact_row p f]
    simp only [answer,ne_eq,not_true_eq_false,false_and,true_and,or_false]
  rw [h,L.exact_row p f]
  simp only [answer,child,node,sn,ne_eq,not_false_eq_true,true_and,false_and,false_or,
    pred_s,lo_cp,hi_cp,branch,h]

end Engine

end Listing
end RR.Internal
