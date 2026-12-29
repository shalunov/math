import RR.ModelLawStep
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

namespace Lottery
namespace Shift

namespace Trial
variable {X : Γ → Real M} {I : Γ → N M}
variable {R : N M → Real M → Real M}

/-- A positive input record, paired with the complete graph of a tape. -/
def buffer (x y : Real M) :=
  tape (fun i => if lo i = 0 then bit x (hi i) else bit (graph y) (hi i))

theorem bufferD {Y : Γ → Real M} (v : RV A X) (u : RV A Y) :
    RV A (fun z => buffer (X z) (Y z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (Num.cond (i.lo.eq (Num.const _)) (bitD v.up i.hi) (bitD (graphD u.up) i.hi))

theorem buffer_bit (x y : Real M) (i : N M) :
    bit (buffer x y) i = if lo i = 0 then bit x (hi i) else bit (graph y) (hi i) := by
  let j := Num.norm (V.root M)
  have h : Inside (fun i => if lo i = 0 then bit x (hi i) else bit (graph y) (hi i)) :=
    graph_exists (Num.cond (j.lo.eq (Num.const _)) (bitD (RV.const _) j.hi)
      (bitD (RV.const _) j.hi))
  rw [buffer,h.bit_tape]
  split <;> rw [bit_bool]

theorem buffer_sample (u : Computes (Null M) a) :
    Produces (fun i x => buffer x (sample (a i))) := by
  have e := Check.eq (o:=Null M) ident.right.left (kon 0)
  have h := Check.eq (samplePC (u.ap ident.left) ident.right.right.left) ident.right.right.right
  apply (((test_check e).both (test_bit ident.right.right)).either
    ((test_check e.neg).both (test_check h))).congr
  intro j x
  rw [buffer_bit]
  by_cases g : lo (hi j) = 0
  · simp only [g,true_and,not_true_eq_false,false_and,or_false,ite_true]
  simp only [g,false_and,not_false_eq_true,true_and,false_or,ite_false,graph_spec]

def addr (s i : N M) := if lo i = 0 then i else cp 1 (cp (cp (S s) (lo (hi i))) (hi (hi i)))
def descend (s : N M) (x : Real M) := tape (fun i => bit x (addr s i))

theorem addrPC (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Computes (Null M) (fun i => addr (a i) (b i)) :=
  v.left.ifz v ((kon _).pair ((u.succ.pair v.right.left).pair v.right.right))

theorem descend_bit (s i : N M) (x : Real M) :
    bit (descend s x) i = bit x (addr s i) := by
  have h : Inside (fun i => bit x (addr s i)) :=
    graph_exists (bitD (RV.const _) ((FnV.fixed (addrPC (kon s) ident).1).call
      (Num.norm (V.root M))))
  rw [descend,h.bit_tape,bit_bool]

theorem descend_produces (r : Produces R) (u : Computes (Null M) a) :
    Produces (fun i x => descend (a i) (R i x)) :=
  (r.get ident.left (addrPC (u.ap ident.left) ident.right)).congr
    (fun _ _ => by rw [descend_bit])

theorem descend_buffer (s : N M) (x y : Real M) :
    descend s (buffer x y) = buffer x (lane (S s) y) := by
  apply Real.by_mem;intro i
  rw [←bit_one,←bit_one,descend_bit,buffer_bit,buffer_bit]
  by_cases h : lo i = 0
  · simp only [addr,h,ite_true]
  simp only [addr,h,ite_false,lo_cp,hi_cp,nz,graph_spec,lane_bit]

theorem first (x y : Real M) : lane 0 (buffer x y) = x := by
  apply Real.by_bit
  intro i
  rw [lane_bit,buffer_bit,lo_cp,hi_cp,ite_eq_left rfl]

theorem lane_produces (r : Produces R) (s : N M) :
    Produces (fun i y => lane s (R i y)) :=
  (r.get ident.left ((kon s).pair ident.right)).congr (fun _ _ => by rw [lane_bit])

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
