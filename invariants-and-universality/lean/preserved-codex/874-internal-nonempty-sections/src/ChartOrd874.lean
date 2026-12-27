import ChartBorel874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
def ordN (i : N B) : N RZ := ⟨i.v,i.ok⟩
include z

theorem ord_zero : ordN z 0 = 0 := by
  exact N.ext (z.empty_ext (A:=(0 : N RZ).v) (native (sm_zf z) (sm_omega z)).empty_spec).symm

theorem ord_succ (i : N B) : ordN z (S i) = S (ordN z i) := by
  apply N.ext
  exact B.ext _ _ (fun x => (z.succ_mem x i.v).trans
    (IU892Transfer.canonicalSucc (sm_zf z) B.omega i.v x).symm)

theorem ord_one : ordN z 1 = 1 := by
  change ordN z (S 0) = S 0
  rw [ord_succ,ord_zero]

def ord_graph (g : Fn RZ) : B.obj := graphOf (M:=RZ) g

theorem ord_rd {f : Fn RZ} (h : Inside f) (i : N B) :
    read B (ord_graph z f) i.v = (f (ordN z i)).v := by
  have g := IU892Transfer.graph_map (sm_zf z) (sm_omega z) h.graph
  have m : B.Map (ord_graph z f) B.omega B.omega := (sm_map z).mp g
  rw [on_map z m i.ok]
  exact z.app_eq m (sm_get.mp (IU892Transfer.graph_at (sm_zf z) (sm_omega z) h.graph (ordN z i)))

theorem rec_agree {f : Fn B} {g : Fn RZ} (a : Inside f) (h : Inside g)
    (p : ordN z (f 0) = g 0)
    (s : ∀ i, ordN z (f i) = g (ordN z i) → ordN z (f (S i)) = g (S (ordN z i)))
    (n : N B) : ordN z (f n) = g (ordN z n) := by
  apply D.ind (r:=fun i => ordN z (f i) = g (ordN z i)) _ _ _ n
  · let i := Num.norm (V.root B)
    refine D.congr (((FnV.fixed a).call i).v.eq ((V.const (ord_graph z g)).rd i.v)) ?_
    intro x
    rw [ord_rd z h]
    exact ⟨fun e => N.ext e,fun e => congrArg N.v e⟩
  · rw [ord_zero]
    exact p
  · intro i hi
    rw [ord_succ]
    exact s i hi

theorem ord_plus (a b : N B) : ordN z (plus a b) = plus (ordN z a) (ordN z b) := by
  apply rec_agree z (f:=plus a) (g:=plus (ordN z a))
    (graph_exists ((Num.const a).add (Num.norm (V.root _))))
    (graph_exists ((Num.const _).add (Num.norm (V.root _)))) _ _ b
  · rw [p0,p0]
  · intro i h
    rw [ps,ps,ord_succ,h]

theorem ord_times (a b : N B) :
    ordN z (times a b) = IU892Transfer.times (ordN z a) (ordN z b) := by
  rw [IU862.Native.Arithmetic.mul_comm]
  apply rec_agree z (f:=times b) (g:=fun i => IU892Transfer.times i (ordN z b))
    (graph_exists (numTimes (Num.const _) (Num.norm (V.root _))))
    (graph_exists (IU892Transfer.timesD (Num.norm (V.root _)) (Num.const _))) _ _ a
  · rw [IU862.Native.Arithmetic.mul_zero,IU892Transfer.time_zero,ord_zero]
  · intro i h
    rw [IU862.Native.Arithmetic.mul_succ,IU892Transfer.time_succ,ord_plus,h]

theorem ratio_read (i j a b : N B) :
    ratioLT i.v j.v a.v b.v ↔ IU.SmallTests.RatLess i.v j.v a.v b.v := by
  have h := IU892Transfer.rat_cmp (sm_zf z) (sm_omega z)
    (ordN z i) (ordN z j) (ordN z a) (ordN z b)
  rw [← ord_times,← ord_times] at h
  exact (cut_ratio i j a b).trans h.symm

#print axioms ord_succ
#print axioms ord_plus
#print axioms ord_times
#print axioms ratio_read
end IU874.Link
