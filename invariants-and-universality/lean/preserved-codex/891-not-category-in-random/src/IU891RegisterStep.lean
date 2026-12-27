import IU891RegisterCode

/-! Native code for one guarded transition and for bounded simulation. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
namespace IU891.Simulation
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

variable {o a b c d : Fn M}

theorem eqIf (ha : Computes o a) (hb : Computes o b) (hc : Computes o c)
    (hd : Computes o d) :
    Computes o (fun i => if a i = b i then c i else d i) := by
  apply (ha.iflt hb hd (hb.iflt ha hd hc)).cong
  intro i
  by_cases h : a i < b i
  · rw [ite_eq_left h,ite_eq_right (ne_of_lt h)]
  rw [ite_eq_right h]
  by_cases k : b i < a i
  · rw [ite_eq_left k,ite_eq_right (ne_of_lt k).symm]
  rw [ite_eq_right k,ite_eq_left (anti ((total _ _).resolve_right k) ((total _ _).resolve_right h))]

def initial (code input : N M) :=
  cp 0 (tab (width code) (fun j => if j = 0 then input else 0))

def writeReg (code st i v : N M) :=
  tab (width code) (fun j => if j = i then v else look (hi st) j)

theorem initial_comp (code : N M) : Computes o (initial code) := by
  apply (Computes.kon _).pair
  apply Computes.tab (r:=fun i j => if j = 0 then i else 0) (Computes.kon (width code))
  exact Computes.ident.right.ifz Computes.ident.left (Computes.kon _)

theorem write_comp (code : N M) (h : Computes o a) (k : Computes o b)
    (v : Computes o c) : Computes o (fun x => writeReg code (a x) (b x) (c x)) := by
  apply Computes.tab (r:=fun x j => if j = b x then c x else look (hi (a x)) j)
    (Computes.kon (width code))
  exact eqIf Computes.ident.right (k.ap Computes.ident.left)
    (v.ap Computes.ident.left) ((h.ap Computes.ident.left).right.look Computes.ident.right)

def tag (code st : N M) := lo (look code (lo st))
def halt (code st : N M) : N M :=
  if lo st < lo code then
    if tag code st = 0 then 0 else if tag code st = 1 then 0 else 1
  else 1

def advance (code : N M) (oracle : Real M) (st : N M) :=
  let w := look code (lo st)
  let i := lo (hi w)
  let y := lo (hi (hi w))
  let n := hi (hi (hi w))
  let v := look (hi st) i
  if lo st < lo code then
    if i < width code then
      if lo w = S 1 then cp y (writeReg code st i (S v))
      else if lo w = S (S 1) then
        if v = 0 then cp n (hi st) else cp y (writeReg code st i (pred v))
      else if lo w = S (S (S 1)) then
        if bit oracle v = 0 then cp n (hi st) else cp y (hi st)
      else st
    else st
  else st

theorem tag_comp (code : N M) : Computes o (tag code) :=
  ((Computes.kon code).look Computes.ident.left).left

theorem halt_comp (code : N M) : Computes o (halt code) :=
  Computes.ident.left.iflt (Computes.kon (lo code))
    ((tag_comp code).ifz (Computes.kon _)
      (eqIf (tag_comp code) (Computes.kon 1) (Computes.kon 0) (Computes.kon 1)))
    (Computes.kon _)

theorem advance_comp (code : N M) (oracle : Real M) :
    Computes (bit oracle) (advance code oracle) := by
  have s := Computes.ident (o:=bit oracle)
  have w := (Computes.kon code).look s.left
  have i := w.right.left
  have y := w.right.right.left
  have n := w.right.right.right
  have v := s.right.look i
  exact s.left.iflt (Computes.kon (lo code))
    (i.iflt (Computes.kon (width code))
      (eqIf w.left (Computes.kon (S 1)) (y.pair (write_comp code s i v.succ))
        (eqIf w.left (Computes.kon (S (S 1)))
          (v.ifz (n.pair s.right) (y.pair (write_comp code s i v.prev)))
          (eqIf w.left (Computes.kon (S (S (S 1))))
            (((Computes.self (bitIn oracle)).ap v).ifz (n.pair s.right) (y.pair s.right)) s))) s) s

def run (code : N M) (oracle : Real M) (input t : N M) :=
  iter (initial code input) (fun _ => advance code oracle) t

theorem run_comp (code : N M) (oracle : Real M) :
    Computes (bit oracle) (fun i => run code oracle (lo i) (hi i)) :=
  Computes.loop (s:=fun _ _ => advance code oracle) Computes.ident.right
    ((initial_comp code).ap Computes.ident.left)
    ((advance_comp code oracle).ap Computes.ident.right.right)

theorem step_def (code : N M) (oracle : Real M) :
    Step (fun _ => advance code oracle) :=
  fun _ h => (FnV.fixed (advance_comp code oracle).1).call h

theorem run_zero (code : N M) (oracle : Real M) (input : N M) :
    run code oracle input 0 = initial code input := iter_zero _ (step_def _ _)

theorem run_succ (code : N M) (oracle : Real M) (input t : N M) :
    run code oracle input (S t) = advance code oracle (run code oracle input t) :=
  iter_succ _ (step_def _ _) _

end IU891.Simulation
