import RR.ModelSpecialize
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R X : Real M} {f : Fn M} {P : N M → Prop} {a : Frame M}
variable {i e k t j n : N M} {p q : Op M}

def redirect (d : Computes (Null M) f) (p : Op M) : Op M where
  live z := p.live (cp (f (lo z)) (hi z))
  need z := p.need (cp (f (lo z)) (hi z))
  test := p.test.pre ((d.ap ident.left).pair ident.right)
  asks := p.asks.ap ((d.ap ident.left).pair ident.right)

theorem redirect_iff (d : Computes (Null M) f) (p : Op M) (R : Real M) (i : N M) :
    Hits (redirect d p) R i ↔ Hits p R (f i) := by
  simp only [Hits,Fires,redirect,lo_cp,hi_cp]

def fork (d : Check (Null M) P) (p q : Op M) : Op M where
  live z := if P (lo z) then p.live z else q.live z
  need z := if P (lo z) then p.need z else q.need z
  test := Finite.selectPC (d.pre ident.left) p.test q.test
  asks := (d.pre ident.left).choose p.asks q.asks

theorem fork_iff (d : Check (Null M) P) (p q : Op M) (R : Real M) (i : N M) :
    Hits (fork d p q) R i ↔ if P i then Hits p R i else Hits q R i := by
  by_cases b : P i <;> simp only [Hits,Fires,fork,lo_cp,b,ite_true,ite_false]

def input (M : Model.{u}) : Op M :=
  ⟨fun z => z = z,fun z => only (lo z),Check.eq ident ident,onlyPC ident.left⟩

theorem input_iff (R : Real M) (i : N M) : Hits (input M) R i ↔ bit R i = 1 := by
  simp only [Hits,Fires,input,lo_cp,true_and,only_spec]
  exact ⟨fun ⟨_,v⟩ => v,fun v => ⟨0,v⟩⟩

def startOp (a : Frame M) : Op M :=
  fork (Check.eq ident.right (kon 0)) (redirect ident.left.left.left (input M))
    (redirect (ident.left.left.left.pair (ident.left.left.right.pair (kon 1)))
      (refineWith a (input M)))

def edgeKey (i k t : N M) := cp (cp i k) t

theorem start_upper (a : Frame M) (R : Real M) (i k : N M) :
    Hits (startOp a) R (edgeKey i k 0) ↔ bit R (lo i) = 1 := by
  simp only [startOp,edgeKey,fork_iff,lo_cp,hi_cp,ite_true,redirect_iff,input_iff]

theorem start_lower (a : Frame M) (R : Real M) (i k : N M) :
    Hits (startOp a) R (edgeKey i k 1) ↔
      Hits (refineWith a (input M)) R (cp (lo i) (cp (hi i) 1)) := by
  simp only [startOp,edgeKey,fork_iff,lo_cp,hi_cp,ite_eq_right nz,redirect_iff]

def switched (M : Model.{u}) : Op M :=
  redirect (ident.left.left.pair (ident.left.right.pair ident.right)) (universal M)

theorem switched_iff (R : Real M) (e i k t : N M) :
    Hits (switched M) R (cp (cp e (cp i k)) t) ↔ Hits (indexed e) R (edgeKey i k t) := by
  rw [switched,redirect_iff]
  simp only [lo_cp,hi_cp,universal_iff,edgeKey]

def nextOp (a : Frame M) : Op M :=
  let d := (compDiv (Null M)).ap ident.right.left.right
  let y := (ident.left.pair (ident.right.left.left.pair d.left)).pair ident.right.right
  fork (Check.eq d.right ident.right.right)
    (redirect y (midpoint a (switched M))) (redirect y (switched M))

def mid (a : Frame M) (R : Real M) (e i k t : N M) :=
  Hits (midpoint a (switched M)) R (cp (cp e (cp i k)) t)

theorem child_specs (a : Frame M) (R : Real M) (e i k : N M) :
    (Hits (nextOp a) R (cp e (edgeKey i (ev k) 0)) ↔ mid a R e i k 0) ∧
    (Hits (nextOp a) R (cp e (edgeKey i (ev k) 1)) ↔ Hits (indexed e) R (edgeKey i k 1)) ∧
    (Hits (nextOp a) R (cp e (edgeKey i (S (ev k)) 0)) ↔ Hits (indexed e) R (edgeKey i k 0)) ∧
    (Hits (nextOp a) R (cp e (edgeKey i (S (ev k)) 1)) ↔ mid a R e i k 1) := by
  simp only [nextOp,edgeKey,fork_iff,lo_cp,hi_cp,div_even,div_odd,
    ite_true,ite_eq_right nz,ite_eq_right (Ne.symm nz),redirect_iff,switched_iff,mid,and_self]

structure Tower (a : Frame M) where
  level : Fn M
  computes : Computes (Null M) level
  initial : ∀ X i, Hits (indexed (level 0)) X i ↔ Hits (startOp a) X i
  step : ∀ n X i, Hits (indexed (level (S n))) X i ↔ Hits (nextOp a) X (cp (level n) i)

theorem build (a : Frame M) : Nonempty (Tower a) := by
  obtain ⟨e,u⟩ := compile_op (startOp a)
  obtain ⟨s,d,v⟩ := specialize (nextOp a)
  let L := iter e (fun _ => s)
  have t : Step (M:=M) (fun _ => s) := fun _ j => (FnV.fixed d.1).call j
  have c : Computes (Null M) L :=
    loop (s:=fun _ _ => s) ident (kon e) (d.ap ident.right.right)
  refine ⟨L,c,fun X i => ?_,fun n X i => ?_⟩
  · rw [show L 0 = e from iter_zero e t,← listed,← listed,u]
  rw [show L (S n) = s (L n) from iter_succ e t n,v]

end RR.Internal.Representation
