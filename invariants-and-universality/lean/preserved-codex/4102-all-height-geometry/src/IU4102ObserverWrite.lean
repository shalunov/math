import IU4102GeometryDescent
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- A move is a number coding an internal finite word. A missing entry
at the current turn is filled by the move itself. Earlier writes win. -/
def WordEntry (J m n y : V) : Prop :=
  ∃ q, val J q m ∧ val q n y

def wordEntryF (J m n y : Nat) : F :=
  ex (both (valF (J+1) 0 (m+1)) (valF 0 (n+1) (y+1)))

theorem wordEntryS (s : Nat → V) (J m n y : Nat) :
    sat (wordEntryF J m n y) s ↔
      WordEntry (s J) (s m) (s n) (s y) := by
  simp only [wordEntryF,WordEntry,exS,andS,valS,push]

def MoveEntry (J h i n y : V) : Prop :=
  ∃ m, val h i m ∧ (WordEntry J m n y ∨
    (n = i ∧ (¬ ∃ u, WordEntry J m n u) ∧ y = m))

def moveEntryF (J h i n y : Nat) : F :=
  ex (both (valF (h+1) (i+1) 0)
    (alt (wordEntryF (J+1) 0 (n+1) (y+1))
      (both (.eq (n+1) (i+1)) (both (.imp (ex (wordEntryF (J+2) 1 (n+2) 0)) .bot)
        (.eq (y+1) 0)))))

theorem moveEntryS (s : Nat → V) (J h i n y : Nat) :
    sat (moveEntryF J h i n y) s ↔
      MoveEntry (s J) (s h) (s i) (s n) (s y) := by
  simp only [moveEntryF,MoveEntry,exS,andS,orS,valS,wordEntryS,sat,Not,push]

def EarliestEntry (J h n y : V) : Prop :=
  ∃ i, MoveEntry J h i n y ∧ ∀ j, j ∈ i → ¬ ∃ u, MoveEntry J h j n u

def earliestEntryF (J h n y : Nat) : F :=
  ex (both (moveEntryF (J+1) (h+1) 0 (n+1) (y+1))
    (.all (.imp (.mem 0 1) (.imp (ex (moveEntryF (J+3) (h+3) 1 (n+3) 0)) .bot))))

theorem earliestEntryS (s : Nat → V) (J h n y : Nat) :
    sat (earliestEntryF J h n y) s ↔
      EarliestEntry (s J) (s h) (s n) (s y) := by
  simp only [earliestEntryF,EarliestEntry,exS,andS,moveEntryS,sat,Not,push]

def TraceAgrees (J h x : V) : Prop :=
  ∀ n y, EarliestEntry J h n y → val x n y

def traceAgreesF (J h x : Nat) : F :=
  .all (.all (.imp (earliestEntryF (J+2) (h+2) 1 0) (valF (x+2) 1 0)))

theorem traceAgreesS (s : Nat → V) (J h x : Nat) :
    sat (traceAgreesF J h x) s ↔
      TraceAgrees (s J) (s h) (s x) := by
  simp only [traceAgreesF,TraceAgrees,earliestEntryS,valS,sat,push]

variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

structure MoveIndex (w J : V) : Prop where
  table : graph J (history w) (el w)
  distinct : inj J

theorem MoveIndex.uniqueMove (index : MoveIndex w J) (gh : maps h d w)
    (e : MoveEntry J h i n x) (e' : MoveEntry J h i n y) : x = y := by
  obtain ⟨m,im,e⟩ := e
  obtain ⟨m',im',e'⟩ := e'
  have eq := unique gh im' im
  subst m'
  rcases e with ⟨q,qm,nx⟩|⟨_,nx,rfl⟩ <;> rcases e' with ⟨q',qm',ny⟩|⟨_,ny,rfl⟩
  · have eq' := index.distinct q' q m qm' qm
    subst q'
    obtain ⟨_,_,g⟩ := (typed index.table qm).1
    exact unique g nx ny
  · exact (ny ⟨x,q,qm,nx⟩).elim
  · exact (nx ⟨y,q',qm',ny⟩).elim
  · rfl

theorem MoveIndex.writeType (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gh : maps h d w) (dw : sub d w) (e : MoveEntry J h i n y) :
    i ∈ d ∧ n ∈ w ∧ y ∈ w := by
  obtain ⟨m,im,e⟩ := e
  obtain ⟨id,mw⟩ := typed gh im
  refine ⟨id,?_⟩
  rcases e with ⟨q,qm,ny⟩|⟨rfl,_,rfl⟩
  · obtain ⟨k,kw,g⟩ := (typed index.table qm).1
    exact ⟨(omegaOrd H hw).1 k kw n (typed g ny).1,(typed g ny).2⟩
  · exact ⟨dw n id,mw⟩

theorem MoveIndex.uniqueFirst (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gh : maps h d w) (dw : sub d w)
    (e : EarliestEntry J h n x) (e' : EarliestEntry J h n y) : x = y := by
  obtain ⟨i,ie,mi⟩ := e
  obtain ⟨j,je,mj⟩ := e'
  have oi := ordMember (omegaOrd H hw) (dw i (index.writeType H hw gh dw ie).1)
  have oj := ordMember (omegaOrd H hw) (dw j (index.writeType H hw gh dw je).1)
  rcases compareOrd H oi oj with (ij|rfl)|ji
  · exact (mj i ij ⟨x,ie⟩).elim
  · exact index.uniqueMove gh ie je
  · exact (mi j ji ⟨y,je⟩).elim


end IU4102.Native
