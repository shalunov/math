import IU611Terms

/-! A strictly causal self-map of the internal Baire space has a fixed
point in the same model. The proof uses definable finite approximations.
No external sequence of moves is converted to a real. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}

omit z in
def Agree (M : Sets.{u}) (n x y : M.obj) : Prop :=
  ∀ i, M.mem i n → get M x i = get M y i

omit z in
def Strict (M : Sets.{u}) (B f : M.obj) : Prop :=
  ∀ n, M.mem n M.omega → ∀ x y, M.mem x B → M.mem y B → Agree M n x y →
    get M (get M f x) n = get M (get M f y) n

omit z in
theorem agreeSub {n k : M.obj} (h : Agree M n x y) (hs : M.sub k n) :
    Agree M k x y := fun i hi => h i (hs i hi)

theorem getVal {a b : M.obj} (hf : M.Map f a b) (hx : M.mem x a) :
    M.mem (f ◃ x) b := by
  rw [getMap hf hx]
  exact (hf.2 _ hx).1

theorem natVal {i : M.obj} (hb : Space M B) (hx : M.mem x B) (hi : M.mem i M.omega) :
    M.mem (x ◃ i) M.omega := getVal ((hb x).mp hx) hi

theorem streamEq {a b : M.obj} (hx : M.Map x a b) (hy : M.Map y a b)
    (h : ∀ i, M.mem i a → x ◃ i = y ◃ i) : x = y := by
  have sub (u v) (hu : M.Map u a b) (hv : M.Map v a b)
      (e : ∀ i, M.mem i a → u ◃ i = v ◃ i) : M.sub u v := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := hu.1 _ ht
    rw [← getMap hu hi,e _ hi,getMap hv hi]
    exact (hv.2 i hi).2
  exact subExt (sub _ _ hx hy h) (sub _ _ hy hx (fun i hi => (h i hi).symm))

theorem zeroStream (hb : Space M B) : ∃ x, M.mem x B := by
  obtain ⟨a,h,_⟩ := makeGraph (P := fun _ y => y = M.empty)
    (a := M.omega) (b := M.omega)
    ⟨blank 0,env M.omega,fun _ _ => by rw [blankH];rfl⟩
    (fun _ _ => ⟨_,z.infinity.1.1,rfl⟩)
    (fun _ _ _ _ _ _ h k => h.trans k.symm)
  exact ⟨a,(hb _).mpr h⟩

def approx (n x f : Nat) : Formula :=
  .all (.imp (.mem 0 (n+1))
    (T.eq (.app (.app (.var (f+1)) (.var (x+1))) 0) (.app (.var (x+1)) 0)))

@[simp] theorem approxH {s : Nat → M.obj} {n i j : Nat} :
    Formula.holds M.mem s (approx n i j) ↔ Agree M (s n) ((s j) ◃ (s i)) (s i) := by
  simp [approx,eval,push,Agree]

theorem fixedPoint (hb : Space M B) (hf : M.Map f B B) (hs : Strict M B f) :
    ∃ x, M.mem x B ∧ f ◃ x = x := by
  have existsA : ∀ n, M.mem n M.omega → ∃ t, M.mem t B ∧ Agree M n (f ◃ t) t := by
    refine induct ⟨ex (conj (.mem 0 2) (approx 1 0 3)),push B (env f),
      fun n => by simp [push,env]⟩ ?_ ?_
    · obtain ⟨u,hu⟩ := zeroStream hb
      exact ⟨u,hu,fun _ h => (z.empty_spec _ h).elim⟩
    rintro n hn ⟨t,ht,ha⟩
    refine ⟨_,getVal hf ht,fun i hi => hs i (omegaTrans M _ (z.infinity.1.2 _ hn) i hi)
      _ _ (getVal hf ht) ht (agreeSub ha ?_)⟩
    rcases succMem.mp hi with h | rfl
    · exact (natOrdinal hn).1 _ h
    exact subRefl _
  have unique (n) (hn : M.mem n M.omega) (a b) (ha : M.mem a B) (hb' : M.mem b B)
      (pa : Agree M n (f ◃ a) a) (pb : Agree M n (f ◃ b) b) : Agree M n a b := by
    intro i hi
    apply Classical.byContradiction
    intro h
    have dp : DefPred M (fun j => a ◃ j ≠ b ◃ j) :=
      ⟨neg (T.eq (.app 1 0) (.app 2 0)),push a (env b), fun j => by
        simp [eval,push,env]⟩
    obtain ⟨j,hj,hne,hm⟩ := minimal dp hi h
    apply hne
    rw [← pa j hj,← pb j hj]
    exact hs j (omegaTrans M _ hn j hj) a b ha hb' (fun k hk =>
      Classical.byContradiction (hm k ((natOrdinal hn).1 j hj k hk) hk))
  let P := fun n v => ∃ t, M.mem t B ∧ Agree M n (f ◃ t) t ∧ v = f ◃ t ◃ n
  have dp : DefRel M P := by
    refine ⟨ex (conj (.mem 0 3) (conj (approx 2 0 4)
      (T.eq 1 (.app (.app 4 0) 2)))),push B (env f),fun n v => ?_⟩
    simp [P,eval,push,env]
  have ht (n) (hn : M.mem n M.omega) : ∃ v, M.mem v M.omega ∧ P n v := by
    obtain ⟨t,ht,ha⟩ := existsA n hn
    exact ⟨_,natVal hb (getVal hf ht) hn,t,ht,ha,rfl⟩
  have hu (n) (hn : M.mem n M.omega) (v w : M.obj) (_ : M.mem v M.omega)
      (_ : M.mem w M.omega) (h : P n v) (k : P n w) : v = w := by
    obtain ⟨a,ha,pa,rfl⟩ := h
    obtain ⟨b,hb',pb,rfl⟩ := k
    exact hs n hn a b ha hb' (unique n hn a b ha hb' pa pb)
  obtain ⟨x,hx,h⟩ := makeGraph dp ht hu
  have hxb := (hb x).mpr hx
  refine ⟨x,hxb,streamEq ((hb _).mp (getVal hf hxb)) hx ?_⟩
  intro n hn
  obtain ⟨a,ha,pa,e⟩ := h n hn
  rw [getMap hx hn,e]
  apply hs n hn _ _ hxb ha
  intro i hi
  have hi' := omegaTrans M n hn i hi
  obtain ⟨b,hb',pb,ei⟩ := h i hi'
  rw [getMap hx hi',ei,← pa i hi]
  exact hs i hi' b a hb' ha
    (unique i hi' b a hb' ha pb (agreeSub pa ((natOrdinal hn).1 i hi)))

end IU611
