import IU611OracleArithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

open IU823FO
variable (J : Inclusion N M)


def Prim (f g : Program M) (i : Numbers M) :=
  iter (f (lo i)) (fun j l => g (cp (lo i) (cp j l))) (hi i)

theorem primUp {f g : Program N} {F G : Program M} (d : Inside g)
    (p : Follows J f F) (q : Follows J g G) : Follows J (Prim f g) (Prim F G) := by
  intro i
  have st : Step (fun j l => g (cp (lo i) (cp j l))) := by
    intro Γ A j k a b
    rw [←d.graph.fun_eq]
    exact IU823FO.Num.val (V.const _) ((IU823FO.Num.const _).cp (a.cp b))
  unfold Prim
  rw [liftIter J (outer:=fun j l => G (cp (lo (liftN J i)) (cp j l))) st,p,loUp J,hiUp J]
  intro j l
  rw [q,cpUp J,cpUp J,loUp J]

structure Bridge (N M : Sets.{u}) [ZF N] [ZF M] where
  send : Numbers N → Numbers M
  inj : ∀ {i j}, send i = send j → i = j
  onto : ∀ j, ∃ i, send i = j
  zero : send 0 = 0
  succ : ∀ i, send (S i) = S (send i)
  lt : ∀ {i j}, send i < send j ↔ i < j
  pair : ∀ i j, send (cp i j) = cp (send i) (send j)
  left : ∀ i, send (lo i) = lo (send i)
  right : ∀ i, send (hi i) = hi (send i)
  prim : ∀ {f g : Program N} {F G : Program M}, Inside g → Inside G →
    (∀ i, send (f i) = F (send i)) → (∀ i, send (g i) = G (send i)) →
      ∀ i, send (Prim f g i) = Prim F G (send i)

def direct : Bridge N M where
  send := liftN J
  inj := liftInj J
  onto := liftSurj J
  zero := liftZero J
  succ := liftSucc J
  lt := liftLt J
  pair := cpUp J
  left := loUp J
  right := hiUp J
  prim := fun hg _ => primUp J hg

namespace Bridge
variable (K : Bridge N M)

def back (x : Numbers M) := Classical.choose (K.onto x)
theorem rightInv (x : Numbers M) : K.send (K.back x) = x := Classical.choose_spec (K.onto x)
theorem leftInv (x : Numbers N) : K.back (K.send x) = x := K.inj (K.rightInv _)

def Rel (f : Program N) (F : Program M) := ∀ i, K.send (f i) = F (K.send i)

theorem reverseRel {f : Program N} {F : Program M} :
    (∀ i, K.back (F i) = f (K.back i)) ↔ K.Rel f F := by
  constructor
  · intro p i
    have h := p (K.send i)
    rw [leftInv] at h
    rw [←h,rightInv]
  intro p i
  obtain ⟨_,rfl⟩ := K.onto i
  rw [←p,leftInv,leftInv]

def reverse : Bridge M N where
  send := K.back
  inj := fun {i j} h => by rw [←K.rightInv i,←K.rightInv j,h]
  onto := fun i => ⟨_,K.leftInv i⟩
  zero := by rw [←K.zero,K.leftInv]
  succ := fun i => by apply K.inj;rw [K.rightInv,K.succ,K.rightInv]
  lt := by
    intro i j
    rw [←K.lt,K.rightInv,K.rightInv]
  pair := fun i j => by apply K.inj;rw [K.rightInv,K.pair,K.rightInv,K.rightInv]
  left := fun i => by apply K.inj;rw [K.rightInv,K.left,K.rightInv]
  right := fun i => by apply K.inj;rw [K.rightInv,K.right,K.rightInv]
  prim := fun h k p q => K.reverseRel.mpr (K.prim k h (K.reverseRel.mp p) (K.reverseRel.mp q))

theorem relate (t : Program N) : K.Rel t (fun i => K.send (t (K.back i))) := by
  intro i
  exact congrArg (fun j => K.send (t j)) (K.leftInv i).symm

theorem Rel.unique {K : Bridge N M} {a : Program N} {f g : Program M}
    (h : K.Rel a f) (k : K.Rel a g) : f = g := by
  funext j
  obtain ⟨i,rfl⟩ := K.onto j
  exact (h i).symm.trans (k i)

end Bridge

end IU611.Hjorth
