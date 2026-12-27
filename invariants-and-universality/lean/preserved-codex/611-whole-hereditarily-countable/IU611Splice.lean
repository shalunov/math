import IU611MeetRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Adds (M : Sets.{u}) (n i j : M.obj) :=
  ∀ a, M.mem a j ↔ M.mem a i ∨ a = n

theorem addsIff : Adds M n i j ↔ j = adjoin M n i :=
  ⟨fun h => z.ext _ _ (fun _ => (h _).trans adjoinH.symm),fun e => e.symm ▸ (fun _ => adjoinH)⟩

theorem cancelAdd (hi : M.sub i n) (hj : M.sub j n)
    (h : adjoin M n i = adjoin M n j) : i = j := by
  apply z.ext
  intro k
  have l : M.mem k (adjoin M n i) ↔ M.mem k (adjoin M n j) := by rw [h]
  rw [adjoinH,adjoinH] at l
  by_cases m : k = n
  · subst k
    exact iff_of_false (bitBefore hi) (bitBefore hj)
  simpa [m] using l

def RowRead (M : Sets.{u}) (n f g j x : M.obj) :=
  M.atPair f j x ∨ ∃ i, M.atPair g i x ∧ Adds M n i j

def Splice (M : Sets.{u}) (n f g h : M.obj) :=
  ∀ t, M.mem t h ↔ ∃ j x, t = M.ordered j x ∧ RowRead M n f g j x

theorem Splice.read (h' : Splice M n f g h) :
    M.atPair h j x ↔ RowRead M n f g j x := by
  refine ⟨?_,fun e => (h' _).mpr ⟨_,_,rfl,e⟩⟩
  intro e
  obtain ⟨_,_,v,m⟩ := (h' _).mp e
  obtain ⟨rfl,rfl⟩ := orderedEq.mp v
  exact m

theorem rowUnique (p : Row M r a n f) (q : Row M r a n g) (h : RowRead M n f g j x)
    (k : RowRead M n f g j y) : x = y := by
  rcases h with l|⟨i,l,m⟩ <;> rcases k with t|⟨b,t,w⟩
  · exact (val (graph p.1) l).2.trans (val (graph p.1) t).2.symm
  · exact False.elim (bitBefore (p.index l) ((w _).mpr (.inr rfl)))
  · exact False.elim (bitBefore (p.index t) ((m _).mpr (.inr rfl)))
  obtain rfl := cancelAdd (q.index l) (q.index t) ((addsIff.mp m).symm.trans (addsIff.mp w))
  exact (val (graph q.1) l).2.trans (val (graph q.1) t).2.symm

theorem spliceExists (p : Row M r a n f) (q : Row M r a n g) :
    ∃ h, M.Map h (M.power (M.succ n)) a ∧ Splice M n f g h := by
  have ex (i) (e : M.mem i (M.power (M.succ n))) :
      ∃ x, M.mem x a ∧ RowRead M n f g i x := by
    obtain ⟨_,b,rfl|rfl⟩ := splitBit ((z.power_spec ..).mp e)
    · exact ⟨_,(p.entry b).1,.inl (p.entry b).2⟩
    exact ⟨_,(q.entry b).1,.inr ⟨_,(q.entry b).2,addsIff.mpr rfl⟩⟩
  obtain ⟨h,hg,l⟩ := makeGraph (P:=RowRead M n f g)
    (by apply L.D.binary;unfold RowRead Adds;repeat' foStep) ex
    (fun _ _ _ _ _ _ => rowUnique p q)
  refine ⟨h,hg,?_⟩
  intro t
  constructor
  · intro e
    obtain ⟨_,hi,rfl⟩ := hg.1 _ e
    exact ⟨_,_,rfl,l _ hi⟩
  rintro ⟨j,x,rfl,u⟩
  have m : M.mem j (M.power (M.succ n)) := by
    apply (z.power_spec ..).mpr
    rcases u with b|⟨_,b,c⟩
    · exact fun _ t => succMem.mpr (.inl (p.index b _ t))
    rw [addsIff.mp c]
    exact growSub (q.index b)
  rw [rowUnique p q u (l _ m)]
  exact (hg.2 _ m).2

theorem spliceRow (p : Row M r a n f) (q : Row M r a n g) (e : Cross M r f g)
    (eqv : EquivalenceOn M c r) (sub : M.sub a c) (m : Splice M n f g h) :
    Row M r a (M.succ n) h := by
  obtain ⟨_,h',u⟩ := spliceExists p q
  have v := z.ext _ _ (fun i => (u i).trans (m i).symm)
  refine ⟨v ▸ h',?_⟩
  intro i j x y f' g'
  rcases m.read.mp f' with l|⟨_,l,_⟩ <;> rcases m.read.mp g' with b|⟨_,b,_⟩
  · exact p.2 _ _ _ _ l b
  · exact e _ _ _ _ l b
  · exact eqv.2.2.1 _ _ (sub _ (p.real b)) (sub _ (q.real l)) (e _ _ _ _ b l)
  exact q.2 _ _ _ _ l b

end IU611.Fusion
