import IU882GenericPoint
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Baire
open Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}


def label (w i : N M) := bool (hi (look w i))
def display (p q : Fn M) := tape (fun i => hi (path p q i))
theorem display_bit (h : Inside p) (k : Inside q) (i) :
    bit (display p q) i = bool (hi (path p q i)) :=
  (Computes.self (pathIn h k)).right.1.bit_tape i

theorem dDisplay {p q : Γ → Fn M} (e : FnV A p) (f : FnV A q) :
    RV A (fun i => display (p i) (q i)) :=
  FnV.tape (t:=fun i j => hi (path (p i) (q i) j)) (Num.hi (dPath e f))

def playStep (first : Prop) (f : Fn M) (n z o : N M) :=
  let s := other M first
  let u := update first f n (lo z) o
  cp u (paint (paint (hi z) s o) (opp s) (hi u))
def fits (first : Prop) (f : Fn M) (x : Real M) (n z o : N M) :=
  ∀ i, lo (hi z) ≤ i → i < lo (hi (playStep first f n z o)) →
    bit x i = label (hi (playStep first f n z o)) i
def task (first : Prop) (f : Fn M) (k : N M) (x : Real M) :=
  ∃ o, fits first f x (lo k) (hi k) o

variable {first : Prop}
theorem dPlay (first : Prop) (h : Inside f) (e : Num A a) (k : Num A b) (l : Num A c) :
    Num A (fun i => playStep first f (a i) (b i) (c i)) := by
  have u := dUpdate first h e k.lo l
  exact u.cp (dPaint (dPaint k.hi (Num.const _) l) (Num.const _) u.hi)

theorem dFits (first : Prop) (h : Inside f) (v : RV A r)
    (e : Num A a) (k : Num A b) (l : Num A c) :
    D A (fun i => fits first f (r i) (a i) (b i) (c i)) := by
  have i := Num.norm (V.last A)
  have w := (dPlay first h e k l).hi.up
  exact D.allN ((k.hi.lo.up.le i).imp ((i.lt w.lo).imp
    ((v.up.bit.call i).eq (w.look i).hi.bool)))
theorem dTask (first : Prop) (h : Inside f) : Defined (task first f) :=
  fun i v => D.exN (dFits first h v.up i.lo.up i.hi.up (Num.norm (V.last _)))

theorem task_open (first : Prop) (f : Fn M) : OpenTest (task first f) := by
  rintro k x ⟨o,d⟩
  exact ⟨lo (hi (playStep first f (lo k) (hi k) o)), fun _ l => ⟨o,fun i a b =>
    (l _ b).symm.trans (d i a b)⟩⟩

theorem task_dense (first : Prop) (f : Fn M) : Dense (task first f) := by
  intro k m x
  let n := lo k
  let z := hi k
  let w := hi z
  let s := other M first
  let l := S (plus (lo w) m)
  let o := cutWord x l
  let u := update first f n (lo z) o
  let v := paint w s o
  let W := paint v (opp s) (hi u)
  have t : lo v = l := by
    unfold v o cutWord
    rw [size_paint,stop,lo_tab,ite_eq_left (ltS.mpr (leP _ _))]
  have E : hi (playStep first f n z o) = W := hi_cp _ _
  let F := fun i => if i < lo w then bit x i else hi (look W i)
  have b : Inside F := by apply graph_exists; unfold F bit; fw
  refine ⟨tape F,?_,o,?_⟩
  · intro i e
    rw [b.bit_tape]
    unfold F
    split
    next => exact (bit_bool _ _).symm
    next a =>
      have il : i < l := trans e (ltS.mpr (leQ _ _))
      have j : i < lo v := by rwa [t]
      rw [← (before v (opp s) (hi u)).2 i j]
      unfold v at j ⊢
      rw [painted j,ite_eq_right a,hi_cp]
      exact own x l _ (by rwa [cutWord,lo_tab])
  · change fits first f (tape F) n z o
    unfold fits
    rw [E]
    intro i e _
    rw [b.bit_tape]
    unfold F
    rw [ite_eq_right (nlt e)]
    rfl

def genericFor (first : Prop) (f : Fn M) (x : Real M) :=
  ∀ i z, ∃ o, fits first f x i z o
theorem generic_large (first : Prop) (h : Inside f) :
    Comeager M (genericFor first f) := by
  apply cover (dTask first h) (task_dense _ _) (task_open _ _)
  intro x l i z
  have e := l (cp i z)
  unfold task at e; rwa [lo_cp,hi_cp] at e
end IU882.Baire
