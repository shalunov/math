import IU881ExcludeFree
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

def restart (x : Real M) := IU821FO.minim (follows d x)
def tagOf (x : Real M) := cp (bit x 0) (cp (restart d x) (digit x (restart d x)))

theorem restartV (w : RV A y) : Num A (fun t => restart d (y t)) :=
  IU821FO.minD (P:=fun t => follows d (y t)) (followsD d w.up (Num.norm (V.last A)))

theorem tagOfV (w : RV A y) : Num A (fun t => tagOf d (y t)) :=
  (w.bit.call (Num.const 0)).cp ((restartV d w).cp (digitV w (restartV d w)))

theorem tag_leading (x : Real M) : lo (tagOf d x) = bit x 0 := lo_cp _ _

theorem restart_spec (p : ∃ i, follows d x i) : Machine.Smallest (follows d x) (restart d x) :=
  IU821FO.min_spec (P:=follows d x) (fun t => followsD d (RV.const _) t) p

def continueWord (z : Real M) (_ a : N M) := predict d 2 a z

theorem continue_step (z : Real M) : Step (continueWord d z) :=
  fun _ v => predictV d _ v (RV.const _)

def runTag (z : Real M) (a n : N M) :=
  IU823FO.iter (hi (hi a)) (continueWord d z) n

theorem runTagV (v : RV A y) (w : Num A i) (h : Num A j) :
    Num A (fun t => runTag d (y t) (i t) (j t)) :=
  Num.iter (s:=fun t => continueWord d (y t)) w.hi.hi h
    (predictV d 2 (Num.norm (V.last _)) v.up.up)

theorem runTag_read (p : ∃ i, follows d x i) (i : N M) :
    runTag d (observes d x) (tagOf d x) i = digit x (restart d x +ₘ i) := by
  apply D.ind (r:=fun j => runTag d (observes d x) (tagOf d x) j =
    digit x (restart d x +ₘ j)) _ _ _ i
  · let j := Num.norm (V.root M)
    exact (runTagV d (RV.const _) (Num.const _) j).eq (digitV (RV.const _) ((Num.const _).add j))
  · rw [runTag,iter_zero _ (continue_step d _),tagOf,hi_cp,hi_cp,p0]
  intro j g
  unfold runTag at g ⊢
  rw [iter_succ _ (continue_step d _),g,ps]
  exact ((restart_spec d p).1 _ (leP _ _)).symm

def readTag (z : Real M) (a : N M) :=
  tape (fun n => look (runTag d z a (S n)) n)

theorem readTagFn (v : RV A y) (w : Num A i) :
    FnV A (fun t n => look (runTag d (y t) (i t) (S n)) n) := by
  have j := Num.norm (V.last A)
  exact (runTagV d v.up w.up j.s).look j

theorem readTagV (v : RV A y) (w : Num A i) :
    RV A (fun t => readTag d (y t) (i t)) := (readTagFn d v w).tape

theorem readTag_exact (p : ∃ i, follows d x i) :
    readTag d (observes d x) (tagOf d x) = x := by
  have e := (readTagFn d (A:=base M) (RV.const (observes d x)) (Num.const (tagOf d x))).internal M.empty
  apply Real.by_bit
  intro i
  have v : i < digitDepth (restart d x +ₘ S i) :=
    tll (next _) (ll (leQ _ _) (start_grows 0 (positiveWidth M 1) _))
  rw [readTag,e.bit_tape,runTag_read d p,digit,Cyl,look_tab (bitIn x) v,bit_bool]

def candidates (z : Real M) := wordGraph M (fun i => (readTag d z i).v)

theorem candidates_table (z : Real M) :
    wordTable M (IU882.C M) (fun i => (readTag d z i).v) :=
  word_table (readTagV d (RV.const z) (Num.norm (V.root M))).v (fun _ => (M.power_spec _ _).mpr (Real.sub _))

theorem candidatesV (w : RV A y) : V A (fun t => candidates d (y t)) :=
  vgraph (V.const _) (readTagV d w.up (Num.norm (V.last A))).v

theorem listed_tag (p : ∃ i, follows d x i) :
    IU823FO.read M (candidates d (observes d x)) (tagOf d x).v = x.v :=
  ((candidates_table d (observes d x)).2 _).trans (congrArg Real.v (readTag_exact d p))
end IU881.Freeze.Block.Fourier
