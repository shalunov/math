import IU611Recur

/-! Stacks for satisfaction over a set structure. Both the stack and
its shift are functions in the ambient model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α}

def Stacks (M : Sets.{u}) (a b : M.obj) :=
  ∀ s, M.mem s b ↔ M.Map s M.omega a

def Pushes (M : Sets.{u}) (x s t : M.obj) :=
  M.atPair t M.empty x ∧ ∀ i, M.mem i M.omega →
    ∀ k, k = M.succ i → ∀ y, M.atPair s i y → M.atPair t k y

theorem D.stacks {u v : α → M.obj} (hu : E.V u) (hv : E.V v) :
    D E (fun x => Stacks M (u x) (v x)) := by unfold Stacks;fo

theorem D.pushes {u v w : α → M.obj} (hu : E.V u) (hv : E.V v) (hw : E.V w) :
    D E (fun x => Pushes M (u x) (v x) (w x)) := by unfold Pushes;fo

macro "stackStep" : tactic => `(tactic| first | apply D.stacks | apply D.pushes | foStep)

def num (M : Sets.{u}) : Nat → M.obj
  | 0 => M.empty
  | n+1 => M.succ (num M n)

theorem numMem (M : Sets.{u}) [Z : ZF M] (n : Nat) : M.mem (num M n) M.omega := by
  induction n with
  | zero => exact Z.infinity.1.1
  | succ i ih => exact Z.infinity.1.2 _ ih

theorem constStack (hx : M.mem x a) : ∃ f, M.Map f M.omega a := by
  obtain ⟨f,h,_⟩ := makeGraph (P := fun _ y => y = x) (a := M.omega) (b := a)
    (by apply D.binary;fo) (fun _ _ => ⟨_,hx,rfl⟩)
    (fun _ _ _ _ _ _ h k => h.trans k.symm)
  exact ⟨_,h⟩

theorem prepend (hf : M.Map f M.omega a) (hx : M.mem x a) :
    ∃ t, M.Map t M.omega a ∧ Pushes M x f t := by
  let P := fun n v => (n = M.empty ∧ v = x) ∨ ∃ i, M.mem i M.omega ∧
    n = M.succ i ∧ M.atPair f i v
  have dp : DefRel M P := by apply D.binary;unfold P;fo
  have ht (n) (hn : M.mem n M.omega) : ∃ y, M.mem y a ∧ P n y := by
    rcases pred hn with rfl|⟨i,hi,rfl⟩
    · exact ⟨_,hx,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,(hf.2 _ hi).1,.inr ⟨i,hi,rfl,(hf.2 _ hi).2⟩⟩
  have un (n) (_ : M.mem n M.omega) (u v) (_ : M.mem u a) (_ : M.mem v a)
      (h : P n u) (k : P n v) : u = v := by
    rcases h with ⟨rfl,rfl⟩|⟨i,hi,rfl,e⟩ <;> rcases k with ⟨q,rfl⟩|⟨j,hj,l,d⟩
    · rfl
    · exact (nonzero _ l.symm).elim
    · exact (nonzero _ q).elim
    rw [succEq hi hj l] at e
    exact (val (graph hf) e).2.trans (val (graph hf) d).2.symm
  obtain ⟨t,h,k⟩ := makeGraph dp ht un
  have edge (n) (hn : M.mem n M.omega) (v) (hv : M.mem v a) (p : P n v) :
      M.atPair t n v := by
    rw [← un _ hn _ _ (h.2 n hn).1 hv (k n hn) p]
    exact (h.2 _ hn).2
  refine ⟨t,h,edge _ z.infinity.1.1 _ hx (.inl ⟨rfl,rfl⟩),?_⟩
  rintro i hi _ rfl y hy
  apply edge _ (z.infinity.1.2 _ hi) y _ (.inr ⟨i,hi,rfl,hy⟩)
  rw [(val (graph hf) hy).2]
  exact (hf.2 i hi).1

def stackView (M : Sets.{u}) (s : M.obj) := fun i => M.app s (num M i)

theorem pushView {s : M.obj} (hf : M.Map f M.omega a)
    (h : Pushes M x s f) (hs : M.Map s M.omega a) :
    stackView M f = push x (stackView M s) := by
  funext i
  cases i with
  | zero => exact (val (graph hf) h.1).2.symm
  | succ i =>
    have hi := numMem M i
    exact (val (graph hf) (h.2 _ hi _ rfl _ (hs.2 _ hi).2)).2.symm

theorem approximate {s : Nat → M.obj} (hs : ∀ i, M.mem (s i) a) (n : Nat) :
    ∃ t, M.Map t M.omega a ∧ ∀ i, i < n → stackView M t i = s i := by
  induction n generalizing s with
  | zero =>
    obtain ⟨f,hf⟩ := constStack (hs 0)
    exact ⟨f,hf,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih (s := fun i => s (i+1)) (fun i => hs (i+1))
    obtain ⟨f,hf,e⟩ := prepend ht (hs 0)
    refine ⟨f,hf,fun i hi => ?_⟩
    rw [pushView hf e ht]
    cases i with
    | zero => rfl
    | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

end IU611.L
