import IU13BTTree

/-! Decode the one letter at each index and read a single coherent tuple
of infinite inputs and labels along the diagonal. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}

def Branch (T : Z) (s : Stem) (k : ℕ) (w : ℕ → Z) :=
  ∀ n, node s k n (fun i => w i.val) ∈ T

theorem branch_iff (tr : Tree a e v T) (s : Stem) (k : ℕ) (w : ℕ → Z) :
    Branch T s k w ↔ ∃ f : ℕ → Frame k, (∀ i, w i = (f i).key) ∧
      (∀ i, Good a e v s i (f i)) ∧ ∀ i j, Together (f i) (f j) := by
  constructor
  · intro h
    have p (n : ℕ) := (node_iff tr s k n _).mp (h n)
    choose F he ht using p
    let f := fun i => F (i+1) ⟨i,Nat.lt_succ_self _⟩
    have eq (i) : w i = (f i).key := congrFun (he (i+1)) ⟨i,Nat.lt_succ_self _⟩
    have take (n) (i : Fin n) : F n i = f i.val :=
      key_inj ((congrFun (he n) i).symm.trans (eq i.val))
    refine ⟨f,eq,fun i => (ht (i+1)).1 ⟨i,Nat.lt_succ_self _⟩,fun i j => ?_⟩
    let n := max i j + 1
    have r := (ht n).2 ⟨i,by unfold n; omega⟩ ⟨j,by unfold n; omega⟩
    rw [take,take] at r
    exact r
  · rintro ⟨f,eq,p,q⟩ n
    exact (node_iff tr _ _ _ _).mpr ⟨fun i => f i.val,funext fun i => eq i.val,
      fun _ => p _,fun _ _ => q _ _⟩

def dx (f : ℕ → Frame k) : Vec k := fun j i => (f i).x j i
def dy (f : ℕ → Frame k) : Vec k := fun j i => (f i).y j i

theorem diagonal {f : ℕ → Frame k} (d : ∀ i, i < (f i).d)
    (c : ∀ i j, Together (f i) (f j)) (i) : Reads (f i) (dx f) (dy f) :=
  fun j => ⟨fun m h => (c i m j m h (d m)).1,fun m h => (c i m j m h (d m)).2⟩

theorem injective_of_reads {f : Frame k} {x y : Vec k} (l : Reads f x y)
    (inj : Function.Injective f.x) : Function.Injective x := by
  intro i j h
  apply inj
  funext m
  by_cases p : m < f.d
  · rw [(l i).1 m p,(l j).1 m p,h]
  · have off (r : Fin k) : f.x r m ≠ true :=
      fun t => p (inside.mp (f.xsub r ((mem_tape m _).mpr t)))
    exact Bool.eq_iff_iff.mpr ⟨fun t => (off _ t).elim,fun t => (off _ t).elim⟩

theorem fixed_labels {f : ℕ → Frame k} {x y : Vec k} (en : Lists e a)
    (p : ∀ i, Good a e v s i (f i)) (r : ∀ i, Reads (f i) x y) :
    ∀ j u, a.val (x j) = some u → y j = u := by
  intro j u h
  obtain ⟨l,hl,hu⟩ := (en _ _).mp h
  funext b
  let i := max l b + 1
  have bl : b < i := by unfold i; omega
  have ll : l < i := by unfold i; omega
  have sm : Same (f i).d ((f i).x j) (e l).1 := by rw [hl]; exact (r i j).1
  exact ((r i j).2 b (bl.trans (p i).1)).symm.trans
    (((p i).2.2.1 j l ll sm b bl).trans (congrFun hu b))

theorem complete_labels {x y : Vec k} (inj : Function.Injective x)
    (fix : ∀ j u, a.val (x j) = some u → y j = u) :
    ∃ L : C → C, Respects L a ∧ ∀ j, L (x j) = y j := by
  let L : C → C := fun z => if h : ∃ j, x j = z then y h.choose else a.total z
  refine ⟨L,?_,?_⟩
  · intro z u hz
    unfold L
    split
    · next h => exact fix _ _ (by rw [h.choose_spec]; exact hz)
    · exact Assignment.total_eq hz
  · intro j
    unfold L
    split
    · next h => exact congrArg y (inj h.choose_spec)
    · next h => exact (h ⟨j,rfl⟩).elim

end IU13B.Search
