import D8111Stamp

/-! A closed parametrization by internally coded numerical sequences.
Each successful point has exactly one parameter. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

def leftSeq (f : Fn M) := fun i => lo (f i)
def rightSeq (f : Fn M) := fun i => hi (f i)
def realOf (f : Fn M) := tape (leftSeq f)
def tripleAddr (p : Plays M) (f : Fn M) :=
  M.ordered ((plays M).addr p) (realOf f).v

def Normal (f : Fn M) := ∀ i, f i = cp (bit (realOf f) i) (hi (f i))
def ClosedSet (r : Real M) (p : Plays M) (f : Fn M) :=
  Normal f ∧ pos (rightSeq f) (nilW M) ∧
    Certified (tripleBasis M) r (tripleAddr p f) (rightSeq f)

theorem leftD (u : FnV A t) : FnV A (fun v => leftSeq (t v)) :=
  (u.up.call (Num.norm (V.last A))).lo
theorem rightD (u : FnV A t) : FnV A (fun v => rightSeq (t v)) :=
  (u.up.call (Num.norm (V.last A))).hi
theorem realD (u : FnV A t) : RV A (fun v => realOf (t v)) := (leftD u).tape
theorem left_in {f : Fn M} (u : Inside f) : Inside (leftSeq f) :=
  (leftD (FnV.fixed (A:=base M) u)).internal M.empty
theorem right_in {f : Fn M} (u : Inside f) : Inside (rightSeq f) :=
  (rightD (FnV.fixed (A:=base M) u)).internal M.empty

def encode (r : Real M) (p : Plays M) (y : Real M) (w : N M) :=
  cp (bit y w) (witness (tripleBasis M) r ((triple M).addr (p,y)) w)
theorem encode_in (r : Real M) (p : Plays M) (y : Real M) : Inside (encode r p y) := by
  let w := Num.norm (V.root M)
  exact graph_exists ((bitD (RV.const y) w).cp
    ((FnV.fixed (witness_in (tripleBasis M) r ((triple M).addr (p,y)))).call w))

theorem encode_real (r : Real M) (p : Plays M) (y : Real M) :
    realOf (encode r p y) = y := by
  apply Real.by_bit
  intro i
  rw [realOf,(left_in (encode_in r p y)).bit_tape,leftSeq,encode,lo_cp,bit_bool]

variable {r : Real M} {p q : Plays M} {f g : Fn M}
theorem closed_sound (h : Well r) (u : Inside f) (t : ClosedSet r p f) :
    eval (tripleBasis M) r ((triple M).addr (p,realOf f)) ∧ f = encode r p (realOf f) := by
  have e := cert_unique _ h (right_in u) t.2.2
  constructor
  · have v := t.2.1
    rw [e,witness_pos _ h] at v
    exact v
  funext i
  exact (t.1 i).trans (congrArg (cp (bit (realOf f) i)) (congrFun e i))

theorem closed_complete (h : Well r) {y : Real M}
    (e : eval (tripleBasis M) r ((triple M).addr (p,y))) : ClosedSet r p (encode r p y) := by
  have eq : rightSeq (encode r p y) = witness (tripleBasis M) r ((triple M).addr (p,y)) :=
    funext fun i => hi_cp _ _
  refine ⟨fun i => ?_,?_⟩
  · rw [encode_real]; simp only [encode,hi_cp]
  rw [eq,tripleAddr,encode_real,witness_pos _ h]
  exact ⟨e,certified _ h _⟩

theorem closed_injective (h : Well r) (u : Inside f) (v : Inside g)
    (t : ClosedSet r p f) (s : ClosedSet r p g) (d : realOf f = realOf g) : f = g :=
  (closed_sound h u t).2.trans ((congrArg (encode r p) d).trans (closed_sound h v s).2.symm)

theorem certD (B : Basis C) (r : RV A x) (z : V A a) (u : FnV A t) :
    D A (fun v => Certified B (x v) (a v) (t v)) := by
  apply D.allN
  let w := Num.norm (V.last A)
  let k := Num.norm (V.last A.up)
  let b := u.up.call w
  apply D.and
  · apply D.imp (b.eq (Num.const _))
    apply D.allN; apply D.neg
    apply reasonD B z.up.up (tagD r.up.up w.up) w.up k
    · exact ((u.up.up.call (childD w.up k)).eq (Num.const 0)).neg
    exact ((u.up.up.call (childD w.up (Num.const 0))).eq (Num.const 0)).neg
  apply D.imp (b.eq (Num.const 0)).neg
  apply D.and
  · apply reasonD B z.up (tagD r.up w) w b.pred
    · exact ((u.up.call (childD w b.pred)).eq (Num.const 0)).neg
    exact ((u.up.call (childD w (Num.const 0))).eq (Num.const 0)).neg
  apply D.allN
  apply D.imp (k.lt b.pred.up)
  apply D.neg
  apply reasonD B z.up.up (tagD r.up.up w.up) w.up k
  · exact ((u.up.up.call (childD w.up k)).eq (Num.const 0)).neg
  exact ((u.up.up.call (childD w.up (Num.const 0))).eq (Num.const 0)).neg

def Addressed (r : Real M) (z : M.obj) (f : Fn M) :=
  Normal f ∧ pos (rightSeq f) (nilW M) ∧
    Certified (tripleBasis M) r (M.ordered z (realOf f).v) (rightSeq f)
theorem addressedD (r : RV A x) (z : V A a) (u : FnV A t) :
    D A (fun v => Addressed (x v) (a v) (t v)) := by
  apply D.and
  · apply D.allN
    let n := Num.norm (V.last A)
    exact (u.up.call n).eq ((bitD (realD u.up) n).cp (u.up.call n).hi)
  exact (((rightD u).call (Num.const _)).eq (Num.const 0)).neg.and
    (certD _ r (z.ord (realD u).v) (rightD u))

end IU8111DC
