import IU4102CanonicalLiftCorrect
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def LiftOutput (w L A b x i y : V) : Prop :=
  FromRecGraph liftProgram (liftEnvironment w L A b x) i y

def liftOutputF (w L A b x i y : Nat) : F :=
  reindex (fun n => match n with
    | 0 => i | 1 => y | 2 => w | 3 => L | 4 => A | 5 => b | _ => x)
    (fromRecGraphF liftProgram 0 1 2)

theorem liftOutputS (s : Nat → V) (w L A b x i y : Nat) :
    sat (liftOutputF w L A b x i y) s ↔ LiftOutput (s w) (s L) (s A) (s b) (s x) (s i) (s y) := by
  let e : Nat → V := push (s i) (push (s y) (liftEnvironment (s w) (s L) (s A) (s b) (s x)))
  unfold liftOutputF
  refine (reindexSat _ _ s e ?_).trans ?_
  · intro n
    rcases n with _|_|_|_|_|_|n <;> rfl
  · have he : (fun n => e (2+n)) = liftEnvironment (s w) (s L) (s A) (s b) (s x) := by
      funext n
      rcases n with _|_|_|_|n
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [Nat.add_comm 2]
        rfl
    have hi : e 0 = s i := rfl
    have hy : e 1 = s y := rfl
    have h := fromRecGraphS liftProgram e 0 1 2
    rw [he,hi,hy] at h
    exact h

theorem liftOutputRead (H : ZF V) {w a L A b x B M i : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (hA : fam A (fun j => le j a)) (aB : succ a B)
    (ia : le i a) (m : RecGraph liftProgram (liftEnvironment w L A b x) B M) :
    ∀ y, LiftOutput w L A b x i y ↔ val M i y := by
  intro y
  have oB := succOrd ha aB
  have ib := (aB i).mpr ia
  refine ⟨?_,?_⟩
  · rintro ⟨R,r,v⟩
    obtain ⟨z,mz⟩ := total m.1 ib
    obtain ⟨S,s,vs⟩ := m.2 i z ib mz
    have tot := canonicalLiftTotal (b := b) (x := x) H hw ha lad hA aB
    have e := recUnique H oB (.inl ib) tot r (recRestrict oB ib m s)
    subst R
    obtain ⟨q,eq⟩ := tot i S (.inl ib) (recRestrict oB ib m s)
    exact (((eq y).mp v).trans ((eq z).mp vs).symm).symm ▸ mz
  · intro h
    obtain ⟨R,r,v⟩ := m.2 i y ib h
    exact ⟨R,recRestrict oB ib m r,v⟩

theorem liftOutputUnique (H : ZF V) {w a L A b x i : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (hA : fam A (fun j => le j a)) (ia : le i a) :
    ∃ y, ∀ z, LiftOutput w L A b x i z ↔ z = y := by
  obtain ⟨B,aB⟩ := adjunction H a a
  obtain ⟨M,m⟩ := canonicalLiftHistory (b := b) (x := x) H hw ha lad hA aB
  obtain ⟨y,h⟩ := m.1.2 i ((aB i).mpr ia)
  exact ⟨y,fun z => (liftOutputRead H hw ha lad hA aB ia m z).trans (h z)⟩

theorem liftOutputCorrect (H : ZF V) {w a L C E Q A b i x y u v : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (A' : fam A (fun j => le j a)) (typeA : ∀ j z, val A j z → row C j z)
    (bi : le b i) (ia : le i a) (cx : row C b x) (cy : row C b y)
    (lu : LiftOutput w L A b x i u) (lv : LiftOutput w L A b y i v) :
    LiftGood C E b i x y u v := by
  obtain ⟨B,aB⟩ := adjunction H a a
  obtain ⟨D,d⟩ := canonicalLiftHistory (b := b) (x := x) H hw ha lad A' aB
  obtain ⟨G,g⟩ := canonicalLiftHistory (b := b) (x := y) H hw ha lad A' aB
  exact canonicalLiftHistoryCorrect H hw ha lad t A' typeA aB cx cy d g i u v bi
    ((liftOutputRead H hw ha lad A' aB ia d u).mp lu)
    ((liftOutputRead H hw ha lad A' aB ia g v).mp lv)

def LiftRecord (C a p : V) : Prop :=
  ∃ b i x, le b i ∧ le i a ∧ row C b x ∧ TagTuple p b i x

def liftRecordF (C a p : Nat) : F :=
  ex (ex (ex (both (alt (.mem 2 1) (.eq 2 1))
    (both (alt (.mem 1 (a+3)) (.eq 1 (a+3))) (both (rowF (C+3) 2 0)
      (tagTupleF (p+3) 2 1 0))))))

theorem liftRecordS (s : Nat → V) (C a p : Nat) :
    sat (liftRecordF C a p) s ↔ LiftRecord (s C) (s a) (s p) := by
  simp only [liftRecordF,LiftRecord,exS,andS,orS,sat,rowS,tagTupleS,push,le]

theorem liftDomain (H : ZF V) {C a : V} (ha : ord a) :
    internal (LiftRecord C a) := by
  obtain ⟨B,aB⟩ := adjunction H a a
  obtain ⟨R,hR⟩ := rangeSetExists H C
  obtain ⟨D,hD⟩ := H.2.2.2.2.1 R
  obtain ⟨U,hU⟩ := pairBound H B D
  obtain ⟨Z,hZ⟩ := pairBound H B U
  obtain ⟨I,hI⟩ := sep H Z (LiftRecord C a) (liftRecordF 1 2 0)
    (push C fun _ => a) (by intro; simp only [liftRecordS,push])
  refine ⟨I,fun p => (hI p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨b,i,x,bi,ia,xb,q,iq,bp⟩
  obtain ⟨D',rD,xD⟩ := xb
  exact hZ b q p ((aB b).mpr (leTrans ha bi ia))
    (hU i x q ((aB i).mpr ia) ((hD x).mpr
      ⟨D',(((hR R).mpr rfl) D').mpr ⟨b,rD⟩,xD⟩) iq) bp

def UniformLift (w L A p y : V) : Prop :=
  ∃ b i x, TagTuple p b i x ∧ LiftOutput w L A b x i y

def uniformLiftF (w L A p y : Nat) : F :=
  ex (ex (ex (both (tagTupleF (p+3) 2 1 0)
    (liftOutputF (w+3) (L+3) (A+3) 2 0 1 (y+3)))))

theorem uniformLiftS (s : Nat → V) (w L A p y : Nat) :
    sat (uniformLiftF w L A p y) s ↔ UniformLift (s w) (s L) (s A) (s p) (s y) := by
  simp only [uniformLiftF,UniformLift,exS,andS,tagTupleS,liftOutputS,push]

/-- One internal evaluator on every actual (source rank, target rank,
source code) triple, including zero, successor and arbitrary limits. -/
theorem uniformCodeLiftBank (H : ZF V) {w a L A C : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (hA : fam A (fun j => le j a)) :
    ∃ M, fam M (LiftRecord C a) ∧
      ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z := by
  refine makeGraph H (liftDomain H ha) (UniformLift w L A)
    (ex (both (pairF 1 2 0) (uniformLiftF 3 4 5 2 0))) (push w (push L fun _ => A))
    (by intros; simp only [exS,andS,pairS,uniformLiftS,push])
    (fun _ _ _ _ => trivial) ?_
  rintro p ⟨b,i,x,_,ia,_,hx⟩
  obtain ⟨y,hy⟩ := liftOutputUnique (b := b) (x := x) H hw ha lad hA ia
  refine ⟨y,fun z => ⟨?_,fun e => ⟨b,i,x,hx,(hy z).mpr e⟩⟩⟩
  rintro ⟨c,j,v,hv,ez⟩
  obtain ⟨rfl,rfl,rfl⟩ := tupleInj hv hx
  exact (hy z).mp ez

end IU4102.Native
