import J821Core
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def bestMove (s : Fn M) (k : N M) (G : M.obj) (h : N M) (a : Real M) :=
  minim (Fits s k G h a)
def advance (s : Fn M) (k : N M) (G : M.obj) (a : Real M) (_i h : N M) :=
  branch s h (lo (bestMove s k G h a))
def walk (s : Fn M) (k : N M) (G : M.obj) (a : Real M) :=
  iter (start M) (advance s k G a)
def reply (s : Fn M) (k : N M) (G : M.obj) (a : Real M) (i : N M) :=
  lo (bestMove s k G (walk s k G a i) a)
def readBit (s : Fn M) (k : N M) (G : M.obj) (a : Real M) (i : N M) :=
  bool (hi (response s (walk s k G a i)))

variable {s : Fn M} {k h : N M} {G : M.obj} {a : Real M}
theorem bestD (hs : Inside s) (k : N M) (G : M.obj) (t : Num A i) (v : RV A x) :
    Num A (fun u => bestMove s k G (i u) (x u)) :=
  minD (P:=fun u => Fits s k G (i u) (x u))
    (fitsD hs _ _ t.up v.up (Num.norm (V.last _)))
theorem advStep (hs : Inside s) (k : N M) (G : M.obj) (a : Real M) :
    Step (advance s k G a) :=
  fun _ t => branchD hs t (bestD hs _ _ t (RV.const _)).lo
theorem walkD (hs : Inside s) (k : N M) (G : M.obj) (v : RV A x) (t : Num A i) :
    Num A (fun u => walk s k G (x u) (i u)) := by
  apply Num.iter (s:=fun u => advance s k G (x u)) (Num.const _) t
  let r := Num.norm (V.last A.up)
  exact branchD hs r (bestD hs _ _ r v.up.up).lo
theorem reply_in (hs : Inside s) (k : N M) (G : M.obj) (a : Real M) :
    Inside (reply s k G a) :=
  graph_exists (bestD hs _ _ (walkD hs _ _ (RV.const _) (Num.norm (V.root _))) (RV.const _)).lo
theorem readBitD (hs : Inside s) (k : N M) (G : M.obj) (v : RV A x) (t : Num A i) :
    Num A (fun u => readBit s k G (x u) (i u)) :=
  (respD hs (walkD hs _ _ v t)).hi.bool

theorem best_spec (hs : Inside s) (p : Can s k G h a) :
    Machine.Smallest (Fits s k G h a) (bestMove s k G h a) :=
  min_spec (P:=Fits s k G h a)
    (fun u => fitsD hs _ _ (Num.const _) (RV.const _) u) p.2

theorem walk_s (hs : Inside s) (k : N M) (G : M.obj) (a : Real M) (i : N M) :
    walk s k G a (S i) = branch s (walk s k G a i) (reply s k G a i) :=
  iter_succ _ (advStep hs k G a) _

theorem walk_env (hs : Inside s) (p : Env M G (start M) a) (d : Pass s k G a)
    (i : N M) : Env M G (walk s k G a i) a := by
  apply D.ind (r:=fun n => Env M G (walk s k G a n) a) _ _ _ i
  · exact envD G (walkD hs k G (RV.const _) (Num.norm (V.root _))) (RV.const _)
  · rw [walk,iter_zero _ (advStep hs _ _ _)]; exact p
  · intro n e
    rw [walk_s hs]
    exact stage_open _ (best_spec hs (d _ e)).1.2.2

theorem walk_history (hs : Inside s) (k : N M) (G : M.obj) (a : Real M) (i : N M) :
    walk s k G a i = cp i (stateI s (reply s k G a) i) := by
  let q := reply s k G a
  have r := reply_in hs k G a
  apply D.ind (r:=fun n => walk s k G a n = cp n (stateI s q n)) _ _ _ i
  · let t := Num.norm (V.root M)
    exact (walkD hs _ _ (RV.const _) t).eq (t.cp (codeI hs (FnV.fixed r) t))
  · rw [walk,iter_zero _ (advStep hs _ _ _),stateI,iter_zero _ (stI hs r)]; rfl
  · intro n e
    rw [walk_s hs,e,branch,response,lo_cp,hi_cp,stateI,iter_succ _ (stI hs r)]
    rfl

theorem walk_safe (hs : Inside s) (p : Env M G (start M) a) (d : Pass s k G a) :
    Safe k (reply s k G a) := by
  intro i
  have e := (best_spec hs (d _ (walk_env hs p d i))).1.2.1
  rw [show lo (walk s k G a i) = i from by rw [walk_history hs,lo_cp]] at e
  exact e

theorem walk_input (hs : Inside s) (p : Env M G (start M) a) (d : Pass s k G a) :
    fstReal (runI s (reply s k G a)) = a := by
  apply ext_one
  intro i
  have e := (d _ (walk_env hs p d i)).1
  rw [walk_history hs,response,lo_cp,hi_cp] at e
  rw [fst_value _ (runI_in hs (reply_in hs k G a)),e]; rfl

theorem walk_output (hs : Inside s) (k : N M) (G : M.obj) (a : Real M) (i : N M) :
    bit (sndReal (runI s (reply s k G a))) i = readBit s k G a i := by
  rw [sndReal,witness,(runI_in hs (reply_in hs k G a)).response.bit_tape,
    readBit,walk_history hs,response,lo_cp,hi_cp]
  rfl
end IU821FO
