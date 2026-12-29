import RR.ModelVote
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

variable {U V : N M → Real M → Real M}

def Produces (U : N M → Real M → Real M) :=
  Test (fun i x => bit (U (lo i) x) (hi i) = 1)

theorem Produces.get (h : Produces U) (d : Computes (Null M) a)
    (e : Computes (Null M) b) : Test (fun i x => bit (U (a i) x) (b i) = 1) :=
  (Test.pre h (d.pair e)).congr (by intro i x; simp only [lo_cp,hi_cp])

theorem Produces.pre (h : Produces U) (d : Computes (Null M) a) :
    Produces (fun i => U (a i)) := h.get (d.ap ident.left) ident.right

theorem Produces.op (h : Produces U) (p : Op M) (d : Computes (Null M) a) :
    Produces (fun i x => applyAt p (a i) (U i x)) :=
  Test.at_row p (A:=fun i => U (lo i)) (h.pre ident.left) (d.ap ident.left) ident.right

theorem produces_input (M : Model.{u}) : Produces (fun (_ : N M) x => x) :=
  test_bit ident.right

theorem produces_record (M : Model.{u}) : Produces (fun (i : N M) _ => record i) :=
  test_record ident.left ident.right

theorem produces_fixed (p : Op M) : Produces (fun (_ : N M) _ => fixed p) :=
  test_fixed p ident.right

def triple (w t k : N M) := cp w (cp t k)
def Query (r : Real M) (w : N M) (x : Real M) (k : N M) :=
  ∃ t, bit r (triple w t k) = 1 ∧ InMask t x

def readRow (r : Real M) (w : N M) (x : Real M) :=
  tape (fun k => if Query r w x k then 1 else 0)

theorem queryD {R X : Γ → Real M} {w k : Γ → N M} (h : RV A R) (v : Num A w)
    (t : RV A X) (l : Num A k) : D A (fun z => Query (R z) (w z) (X z) (k z)) := by
  apply D.exN
  let j := Num.norm (V.last A)
  apply D.and ((bitD h.up (v.up.cp (j.cp l.up))).eq (Num.const _))
  apply D.allN
  let q := Num.norm (V.last A.up)
  exact (maskD j.up q).imp ((bitD t.up.up q).eq (Num.const _))

theorem readRow_spec (r : Real M) (w : N M) (x : Real M) (k : N M) :
    bit (readRow r w x) k = 1 ↔ Query r w x k := by
  have t : Inside (fun j => if Query r w x j then (1 : N M) else 0) :=
    graph_exists (Num.cond (queryD (RV.const _) (Num.const _) (RV.const _) (Num.norm (V.root M)))
      (Num.const _) (Num.const _))
  by_cases q : Query r w x k <;>
    simp only [readRow,t.bit_tape,q,ite_true,ite_false,b1,b0,Ne.symm nz]

theorem Produces.mask (h : Produces U) (d : Computes (Null M) a) :
    Test (fun i x => InMask (a i) (U i x)) := by
  let F := fun i j x => Mask (a i) j → bit (U i x) j = 1
  have v : Test (fun z => F (lo z) (hi z)) :=
    Test.unless (maskPC (d.ap ident.left) ident.right) h
  exact (Test.every (F:=F) v d.left).congr fun _ _ =>
    ⟨fun u j q => u j q.1 q,fun u j _ => u j⟩

theorem Produces.read (h : Produces U) (d : Computes (Null M) a) (v : Produces V) :
    Produces (fun i x => readRow (U i x) (a i) (V i x)) := by
  let F := fun i t x => bit (U (lo i) x) (triple (a (lo i)) t (hi i)) = 1 ∧ InMask t (V (lo i) x)
  have z : Test (fun q => F (lo q) (hi q)) :=
    (h.get ident.left.left ((d.ap ident.left.left).pair (ident.right.pair ident.left.right))).both
      ((v.pre ident.left.left).mask ident.right)
  exact (Test.ex (F:=F) z).congr fun _ _ => (readRow_spec _ _ _ _).symm

end Listing
end RR.Internal
