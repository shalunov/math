import IU4102ObserverFollow
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

def MoveBound (w J h i : V) : Prop :=
  ∃ k, k ∈ w ∧ ∀ j n y, j ∈ i → MoveEntry J h j n y → n ∈ k

def moveBoundF (w J h i : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.imp (.mem 2 (i+4))
    (.imp (moveEntryF (J+4) (h+4) 2 1 0) (.mem 1 3)))))))

theorem moveBoundS (s : Nat → V) (w J h i : Nat) :
    sat (moveBoundF w J h i) s ↔
      MoveBound (s w) (s J) (s h) (s i) := by
  simp only [moveBoundF,MoveBound,andS,sat,exS,moveEntryS,push]

theorem jointLength (H : ZF V) (hw : omega w) (iw : i ∈ w) (jw : j ∈ w) :
    ∃ k, k ∈ w ∧ sub i k ∧ sub j k := by
  have ow := omegaOrd H hw
  rcases compareOrd H (ordMember ow iw) (ordMember ow jw) with ij|ji
  · exact ⟨j,jw,subOfLe (ordMember ow jw) ij,fun _ x => x⟩
  · exact ⟨i,iw,fun _ x => x,ow.2 i iw j ji⟩

theorem MoveIndex.bound (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (dw : d ∈ w) (gh : maps h d w) : MoveBound w J h d := by
  refine stepInduction H hw (MoveBound w J h) (moveBoundF 1 2 3 0)
    (push w (push J fun _ => h)) (by intro; simp only [moveBoundS,push]) ?_ ?_ d dw
  · exact fun i iw zi => ⟨i,iw,fun j _ _ ji _ => (zi j ji).elim⟩
  rintro i j _ jw ij ⟨k,kw,old⟩
  obtain ⟨l,lw,kl,jl⟩ := jointLength H hw kw jw
  have more : ∃ r, r ∈ w ∧ ∀ m q, val h i m → val J q m → ∀ n y, val q n y → n ∈ r := by
    by_cases has : ∃ m q, val h i m ∧ val J q m
    · obtain ⟨m,q,im,qm⟩ := has
      obtain ⟨r,rw,gq⟩ := (typed index.table qm).1
      refine ⟨r,rw,?_⟩
      intro m' q' im' qm' n y ny
      have em := unique gh im' im
      subst m'
      have eq := index.distinct q' q m qm' qm
      subst q'
      exact (typed gq ny).1
    · exact ⟨l,lw,fun m q im qm => (has ⟨m,q,im,qm⟩).elim⟩
  obtain ⟨r,rw,more⟩ := more
  obtain ⟨b,bw,lb,rb⟩ := jointLength H hw lw rw
  refine ⟨b,bw,?_⟩
  intro a n y aj e
  rcases (ij a).mp aj with ai|rfl
  · exact lb n (kl n (old a n y ai e))
  · rcases e with ⟨m,im,⟨q,qm,ny⟩|⟨eq,_⟩⟩
    · exact rb n (more m q im qm n y ny)
    · exact lb n (jl n (eq.symm ▸ aj))

def SameWord (x y k : V) : Prop := ∀ n v, n ∈ k → (val x n v ↔ val y n v)

theorem SameWord.refl (x k : V) : SameWord x x k := fun _ _ _ => Iff.rfl

theorem SameWord.cut (eq : SameWord x y k) (ik : sub i k) :
    SameWord x y i := fun n v ni => eq n v (ik n ni)

theorem MoveIndex.clopen (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (dw : d ∈ w) (gh : maps h d w) :
    ∃ k, k ∈ w ∧ ∀ x y, SameWord x y k → (TraceAgrees J h x ↔ TraceAgrees J h y) := by
  obtain ⟨k,kw,bound⟩ := index.bound H hw dw gh
  have cut {n y : V} (e : EarliestEntry J h n y) : n ∈ k := by
    obtain ⟨i,ie,_⟩ := e
    exact bound i n y (typed gh ie.choose_spec.1).1 ie
  exact ⟨k,kw,fun x y same =>
    ⟨fun tr n v e => (same n v (cut e)).mp (tr n v e),
     fun tr n v e => (same n v (cut e)).mpr (tr n v e)⟩⟩


end IU4102.Native
