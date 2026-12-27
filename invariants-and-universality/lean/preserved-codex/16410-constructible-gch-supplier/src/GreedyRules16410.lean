import GreedySelect16410
import AbsoluteOps16410
/-! Internal rule codes. An input ordinal specifies the literal level.
All other inputs are previously enumerated arguments. Pair also constructs
variable names, parameter names and the binary argument rosters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

open Readback

structure Op (M : ZFCModel.{0}) where
  run : M.obj → M.obj → M.obj → M.obj
  test : ∀ a x y z : Nat, Test M (fun s =>
    (s z).val=run (s a).val (s x).val (s y).val)

def atOp (M : ZFCModel.{0}) (w : Bool) : Op M :=
  ⟨atom M w,fun a x y z => (Readback.U.atomG w z a x y).test M⟩

def imOp (M : ZFCModel.{0}) : Op M :=
  ⟨imp M,fun a x y z => (Readback.U.impG z a x y).test M⟩

def quOp (M : ZFCModel.{0}) : Op M :=
  ⟨fun S x _ => quant M S x x,fun a x _ z => (Readback.U.quantG z a x).test M⟩

def pairRule (M : ZFCModel.{0}) : Rule M :=
  ⟨fun x y z => z=ordPair M x y,fun _ _ _ _ h k => h.trans k.symm,
    fun x y z => Test.ordered M z x y⟩

def plotRule (lit : Literal M) : Rule M where
  call i y z := M.Ordinal i.val ∧ z.val=plot M (L M i.val) y.val
  uniq _ _ _ _ h k := Subtype.ext (h.2.trans k.2.symm)
  test i y z := by
    have d : Test M (fun s => ∃ B : Obj M, (M.Ordinal (s i).val ∧ B.val=L M (s i).val) ∧
        (s z).val=plot M B.val (s y).val) := by
      apply Test.some; apply Test.both; apply lit
      exact (Readback.U.plotG (z+1) 0 (y+1)).test M
    apply d.congr
    intro s
    constructor
    · rintro ⟨B,⟨o,e⟩,k⟩
      rw [e] at k
      exact ⟨o,k⟩
    rintro ⟨o,k⟩
    exact ⟨⟨_,inL_level o⟩,⟨o,rfl⟩,k⟩

def binary (lit : Literal M) (op : Op M) : Rule M where
  call i p z := M.Ordinal i.val ∧ ∃ x y : Obj M, p=ordPair M x y ∧
    z.val=op.run (smallSeq M (L M i.val)) x.val y.val
  uniq _ _ _ _ h k := by
    obtain ⟨x,y,g,j⟩ := h.2
    obtain ⟨u,v,t,l⟩ := k.2
    obtain ⟨rfl,rfl⟩ := hit_unique (g.symm.trans t)
    exact Subtype.ext (j.trans l.symm)
  test i p z := by
    have d : Test M (fun s => ∃ B S w x y : Obj M, (M.Ordinal (s i).val ∧ B.val=L M (s i).val) ∧
        (w.val=M.omega ∧ S.val=smallSeq M B.val) ∧ s p=ordPair M x y ∧
        (s z).val=op.run S.val x.val y.val) := by
      apply Test.some;apply Test.some;apply Test.some;apply Test.some;apply Test.some
      apply Test.both;apply lit
      apply Test.both;apply test_small
      apply Test.both;apply Test.ordered;apply op.test
    apply d.congr
    intro s
    constructor
    · rintro ⟨B,S,w,x,y,⟨o,e⟩,⟨_,v⟩,g,k⟩
      rw [v,e] at k
      exact ⟨o,x,y,g,k⟩
    rintro ⟨o,x,y,g,k⟩
    exact ⟨⟨_,inL_level o⟩,⟨_,small_inL (inL_level o)⟩,omegaL M,x,y,⟨o,rfl⟩,⟨rfl,rfl⟩,g,k⟩

def grammar (lit : Literal M) :=
  [pairRule M, binary lit (atOp M true), binary lit (atOp M false),
    binary lit (imOp M), binary lit (quOp M), plotRule lit]

variable {lit : Literal M} {i u v : M.obj}

theorem Covers.pair (c : Covers M (grammar lit) U I A)
    (a : M.mem u A.val) (b : M.mem v A.val) (d : M.mem (M.ordered u v) U.val) :
    M.mem (M.ordered u v) A.val :=
  c.2 (pairRule M) (by simp only [grammar, List.mem_cons, true_or])
    ⟨_,inL_down A.2 a⟩ ⟨_,inL_down A.2 b⟩ ⟨_,inL_down U.2 d⟩ a b d (Subtype.ext rfl)

theorem Covers.binary (c : Covers M (grammar lit) U I A)
    (op : Op M) (h : GreedyOrder.binary lit op ∈ grammar lit) (o : M.Ordinal i)
    (t : M.mem i I.val) (a : M.mem u A.val) (b : M.mem v A.val)
    (d : M.mem (M.ordered u v) U.val)
    (e : M.mem (op.run (smallSeq M (L M i)) u v) U.val) :
    M.mem (op.run (smallSeq M (L M i)) u v) A.val := by
  let x : Obj M := ⟨_,inL_down A.2 a⟩
  let y : Obj M := ⟨_,inL_down A.2 b⟩
  exact c.2 _ h ⟨_,inL_ordinal o⟩ (ordPair M x y) ⟨_,inL_down U.2 e⟩
    (c.1 _ t) (c.pair a b d) e ⟨o,x,y,rfl,rfl⟩

theorem Covers.plot (c : Covers M (grammar lit) U I A) (o : M.Ordinal i)
    (t : M.mem i I.val) (a : M.mem u A.val)
    (e : M.mem (Construct.plot M (L M i) u) U.val) :
    M.mem (Construct.plot M (L M i) u) A.val :=
  c.2 (plotRule lit) (by simp only [grammar,List.mem_cons,true_or,or_true])
    ⟨_,inL_ordinal o⟩ ⟨_,inL_down A.2 a⟩ ⟨_,inL_down U.2 e⟩
    (c.1 _ t) a e ⟨o,rfl⟩

end IU16410.Construct.GreedyOrder
