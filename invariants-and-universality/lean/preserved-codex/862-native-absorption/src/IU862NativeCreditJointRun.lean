import IU862NativeCreditReplayII
import J821Masks

/-! Numeric simultaneous play of two fixed strategies on one tape.
The least move test is internal, and there is no use of dependent
choice on reals. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7100000
set_option maxRecDepth 7200

variable {Γ : Type u} {C : Ctx M Γ}
local infixl:70 " *ₘ " => times

def JointStateCode (H K q r w : N M) :=
  cp (cp H K) (cp (cp q r) w)

def SeqHist (side : Bool) (w : N M) :=
  if side then lo (lo w) else hi (lo w)

def SeqCredit (side : Bool) (w : N M) :=
  if side then lo (lo (hi w)) else hi (lo (hi w))

def SeqWord (w : N M) := hi (hi w)

theorem numSeqHist (side : Bool) {w : Γ → N M} (dw : Num C w) :
    Num C (fun t => SeqHist side (w t)) := by cases side; exact dw.lo.hi; exact dw.lo.lo

theorem numSeqCredit (side : Bool) {w : Γ → N M} (dw : Num C w) :
    Num C (fun t => SeqCredit side (w t)) := by cases side; exact dw.hi.lo.hi; exact dw.hi.lo.lo

theorem numSeqWord {w : Γ → N M} (dw : Num C w) :
    Num C (fun t => SeqWord (w t)) := dw.hi.hi

@[simp] theorem seqHist_left (H K q r w : N M) : SeqHist true (JointStateCode H K q r w) = H := by
  simp [SeqHist,JointStateCode]

@[simp] theorem seqHist_right (H K q r w : N M) : SeqHist false (JointStateCode H K q r w) = K := by
  simp [SeqHist,JointStateCode]

@[simp] theorem seqCredit_left (H K q r w : N M) : SeqCredit true (JointStateCode H K q r w) = q := by
  simp [SeqCredit,JointStateCode]

@[simp] theorem seqCredit_right (H K q r w : N M) : SeqCredit false (JointStateCode H K q r w) = r := by
  simp [SeqCredit,JointStateCode]

@[simp] theorem seqWord_code (H K q r w : N M) : SeqWord (JointStateCode H K q r w) = w := by
  simp [SeqWord,JointStateCode]

def SeqWordTape (w : N M) := tape (look w)

theorem rvSeqWordTape {w : Γ → N M} (dw : Num C w) :
    RV C (fun t => SeqWordTape (w t)) := by
  have d : FnV C (fun t j => look (w t) j) := dw.up.look (Num.norm (V.last C))
  exact d.tape

theorem seqWordTape_bit (w j : N M) :
    bit (SeqWordTape w) j = bool (look w j) :=
  (graph_exists ((Num.const w).look (Num.norm (V.root M))) :
    Inside (look w)).bit_tape _

def SeqExtend (n w b : N M) := tab (S n) (fun j => if j < n then look w j else b)

theorem numSeqExtend {n w b : Γ → N M} (dn : Num C n) (dw : Num C w) (db : Num C b) :
    Num C (fun t => SeqExtend (n t) (w t) (b t)) :=
  let j := Num.norm (V.last C)
  dn.s.tab (Num.cond (j.lt dn.up) (dw.up.look j) db.up)

theorem seqExtend_read (n w b : N M) {j : N M} (e : j < S n) :
    look (SeqExtend n w b) j = if j < n then look w j else b := by
  apply look_tab _ e
  apply graph_exists
  let k := Num.norm (V.root M)
  exact Num.cond (k.lt (Num.const n)) ((Num.const w).look k) (Num.const b)

theorem seqExtend_prefix (n w b : N M) :
    TapePrefix M (S n) (SeqWordTape (SeqExtend n w b)) (ChildTape M (SeqWordTape w) n b) := by
  intro j d
  rw [seqWordTape_bit,seqExtend_read _ _ _ d,child_tape_bit]
  rcases ltS.mp d with rfl|h
  · rw [ite_eq_right (ir _),ite_eq_left rfl]
  · rw [ite_eq_left h,ite_eq_right (ne_of_lt h),seqWordTape_bit]

def PairCreditSurplus (M : Model.{u}) (g : M.obj) (n : N M) (x : Real M) (q r : N M) :=
  cutHas (TapeMassAt M g n x) (qAdd (qRead M q.v) (qRead M r.v))

theorem vQAddWord {x y : Γ → M.obj} (dx : V C x) (dy : V C y) :
    V C (fun t => qCode (qAdd (qRead M (x t)) (qRead M (y t)))) :=
  let d₀ := numQReadDen dx
  let d₁ := numQReadDen dy
  let n₀ := numQReadNum dx
  let n₁ := numQReadNum dy
  (((numTimes n₀ d₁).add (numTimes n₁ d₀)).cp (numTimes d₀ d₁)).v

theorem dPairCreditSurplus (g : M.obj) {n q r : Γ → N M} {x : Γ → Real M}
    (dn : Num C n) (dx : RV C x) (dq : Num C q) (dr : Num C r) :
    D C (fun t => PairCreditSurplus M g (n t) (x t) (q t) (r t)) :=
  (vQAddWord dq.v dr.v).mem (vTapeMassAt g dn dx)

def PairFits (M : Model.{u}) (g : M.obj) (s t : Fn M) (n w a : N M) :=
  let x := SeqWordTape (SeqWord w)
  let b := IU821FO.moveII s n (SeqHist true w) (lo a)
  let d := IU821FO.moveII t n (SeqHist false w) (hi a)
  LegalCredit M g n x (SeqCredit true w) (lo a) ∧
  LegalCredit M g n x (SeqCredit false w) (hi a) ∧
  LegalChoice (lo a) b ∧ LegalChoice (hi a) d ∧ b = d ∧
  PairCreditSurplus M g (S n) (ChildTape M x n b) (PickCredit (lo a) b) (PickCredit (hi a) d)

theorem dPairFits (g : M.obj) {s t : Γ → Fn M} {n w a : Γ → N M}
    (ds : FnV C s) (dt : FnV C t) (dn : Num C n) (dw : Num C w) (da : Num C a) :
    D C (fun j => PairFits M g (s j) (t j) (n j) (w j) (a j)) :=
  let dx := rvSeqWordTape (numSeqWord dw)
  let b := numCreditResponse ds dn (numSeqHist true dw) da.lo
  let d := numCreditResponse dt dn (numSeqHist false dw) da.hi
  (dLegalCredit g dn (numSeqCredit true dw) da.lo dx).and
    ((dLegalCredit g dn (numSeqCredit false dw) da.hi dx).and
      ((dLegalChoice da.lo b).and ((dLegalChoice da.hi d).and
        ((b.eq d).and (dPairCreditSurplus g dn.s (rvChildTape dx dn b)
          (numPickCredit da.lo b) (numPickCredit da.hi d))))))

def PairMin (M : Model.{u}) (g : M.obj) (s t : Fn M) (n w : N M) :=
  IU821FO.minim (PairFits M g s t n w)

theorem numPairMin (g : M.obj) {s t : Γ → Fn M} {n w : Γ → N M}
    (ds : FnV C s) (dt : FnV C t) (dn : Num C n) (dw : Num C w) :
    Num C (fun j => PairMin M g (s j) (t j) (n j) (w j)) :=
  IU821FO.minD (dPairFits g ds.up dt.up dn.up dw.up (Num.norm (V.last C)))

theorem pairMin_spec (g : M.obj) {s t : Fn M} (hs : Inside s) (ht : Inside t) (n w : N M)
    (e : ∃ a, PairFits M g s t n w a) : PairFits M g s t n w (PairMin M g s t n w) :=
  (IU821FO.min_spec (fun d =>
    dPairFits g (FnV.fixed hs) (FnV.fixed ht) (Num.const n) (Num.const w) d) e).1

def JointAdvance (M : Model.{u}) (g : M.obj) (s t : Fn M) (n w : N M) :=
  let d := PairMin M g s t n w
  let H := SeqHist true w
  let K := SeqHist false w
  let b := IU821FO.moveII s n H (lo d)
  let c := IU821FO.moveII t n K (hi d)
  JointStateCode (cp H (cp (lo d) b)) (cp K (cp (hi d) c))
    (PickCredit (lo d) b) (PickCredit (hi d) c) (SeqExtend n (SeqWord w) b)

def JointRun (M : Model.{u}) (g : M.obj) (s t : Fn M) (q r : N M) :=
  iter (JointStateCode 0 0 q r 0) (JointAdvance M g s t)

theorem numJointAdvance (g : M.obj) {s t : Γ → Fn M} {n w : Γ → N M}
    (ds : FnV C s) (dt : FnV C t) (dn : Num C n) (dw : Num C w) :
    Num C (fun j => JointAdvance M g (s j) (t j) (n j) (w j)) :=
  let d := numPairMin g ds dt dn dw
  let H := numSeqHist true dw
  let K := numSeqHist false dw
  let b := numCreditResponse ds dn H d.lo
  let c := numCreditResponse dt dn K d.hi
  ((H.cp (d.lo.cp b)).cp (K.cp (d.hi.cp c))).cp
    (((numPickCredit d.lo b).cp (numPickCredit d.hi c)).cp (numSeqExtend dn (numSeqWord dw) b))

theorem jointAdvance_step (g : M.obj) {s t : Fn M} (hs : Inside s) (ht : Inside t) :
    Step (JointAdvance M g s t) :=
  fun n w => numJointAdvance g (FnV.fixed hs) (FnV.fixed ht) n w

theorem numJointRun (g : M.obj) {s t : Fn M} (hs : Inside s) (ht : Inside t)
    (q r : N M) {n : Γ → N M} (dn : Num C n) :
    Num C (fun j => JointRun M g s t q r (n j)) :=
  Num.iter (s:=fun _ => JointAdvance M g s t) (Num.const (JointStateCode 0 0 q r 0)) dn
    (numJointAdvance g (FnV.fixed hs) (FnV.fixed ht)
      (Num.norm (V.last C).up) (Num.norm (V.last C.up)))

theorem jointRun_zero (g : M.obj) {s t : Fn M} (hs : Inside s) (ht : Inside t) (q r : N M) :
    JointRun M g s t q r 0 = JointStateCode 0 0 q r 0 :=
  iter_zero _ (jointAdvance_step g hs ht)

theorem jointRun_succ (g : M.obj) {s t : Fn M} (hs : Inside s) (ht : Inside t) (q r n : N M) :
    JointRun M g s t q r (S n) = JointAdvance M g s t n (JointRun M g s t q r n) :=
  iter_succ _ (jointAdvance_step g hs ht) _

end IU862.Native.Arithmetic
end
