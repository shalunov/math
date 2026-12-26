import IU4102PhysicalParent
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def PhysicalParentRecord (w a L W i p : V) : Prop :=
  ∃ k r m q, pair q r m ∧ pair p k q ∧ PhysicalParent w a L W i k r m

def physicalParentRecordF (w a L W i p : Nat) : F :=
  ex (ex (ex (ex (both (pairF 0 2 1) (both (pairF (p+4) 3 0)
    (physicalParentF (w+4) (a+4) (L+4) (W+4) (i+4) 3 2 1))))))

theorem physicalParentRecordS (s : Nat → V) (w a L W i p : Nat) :
    sat (physicalParentRecordF w a L W i p) s ↔
      PhysicalParentRecord (s w) (s a) (s L) (s W) (s i) (s p) := by
  simp only [physicalParentRecordF,PhysicalParentRecord,exS,andS,pairS,physicalParentS,push]

def PhysicalParentRow (w a L W i U : V) : Prop :=
  ∀ p, p ∈ U ↔ PhysicalParentRecord w a L W i p

def physicalParentRowF (w a L W i U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (physicalParentRecordF (w+1) (a+1) (L+1) (W+1) (i+1) 0))

theorem physicalParentRowS (s : Nat → V) (w a L W i U : Nat) :
    sat (physicalParentRowF w a L W i U) s ↔ PhysicalParentRow (s w) (s a) (s L) (s W) (s i) (s U) := by
  simp only [physicalParentRowF,PhysicalParentRow,sat,iffS,physicalParentRecordS,push]

theorem physicalParentRowExists (H : ZF V) {w a L W i j : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (bank : PhysicalWordBijections w a L W)
    (ia : i ∈ a) (sj : succ j i) : ∃ U, ∀ Z, PhysicalParentRow w a L W i Z ↔ Z = U := by
  obtain ⟨V',ev⟩ := pairBound H a w
  obtain ⟨K,ek⟩ := pairBound H w V'
  obtain ⟨U,eu⟩ := sep H K (PhysicalParentRecord w a L W i)
    (physicalParentRecordF 1 2 3 4 5 0) (push w (push a (push L (push W fun _ => i))))
    (by intro; simp only [physicalParentRecordS,push])
  have e : PhysicalParentRow w a L W i U := by
    intro p
    refine (eu p).trans (and_iff_right_of_imp ?_)
    rintro ⟨k,r,m,q,qr,pq,stem⟩
    obtain ⟨kw,rj,mw⟩ := physicalParentTyped H hw lad bank sj stem
    exact ek k q p kw (ev r m q (ha.1 i ia r ((sj r).mpr rj)) mw qr) pq
  exact ⟨U,fun Z => ⟨fun h => ext H fun p => (h p).trans (e p).symm,fun f => f.symm ▸ e⟩⟩

theorem physicalParentRead (H : ZF V) {w a L W i Z k r m : V}
    (z : PhysicalParentRow w a L W i Z) :
    ParentCoord Z k r m ↔ PhysicalParent w a L W i k r m := by
  constructor
  · rintro ⟨q,⟨p,hp,kq⟩,qrm⟩
    obtain ⟨k',r',m',q',qrm',kq',stem⟩ := (z p).mp hp
    obtain ⟨rfl,rfl⟩ := pairInj kq kq'
    obtain ⟨rfl,rfl⟩ := pairInj qrm qrm'
    exact stem
  · intro h
    obtain ⟨q,qrm⟩ := pairExists H r m
    obtain ⟨p,kq⟩ := pairExists H k q
    exact ⟨q,⟨p,(z p).mpr ⟨k,r,m,q,qrm,kq,h⟩,kq⟩,qrm⟩

/-- Construct the complete parent plan internally by Separation and
Replacement on the genuine spaced ladder and physical word bijections.
Roots are absence of a physical parent, never a chosen bogus address. -/
theorem actualLayoutFromSpacedWords (H : ZF V) {w a L W : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W) :
    ∃ P, RawAddressLayout w a L W P ∧
      ∀ i Z k r m, val P i Z → (ParentCoord Z k r m ↔ PhysicalParent w a L W i k r m) := by
  obtain ⟨D,d⟩ := sep H a (fun i => ∃ j, succ j i) (ex (succF 0 1)) (fun _ => a)
    (by intro; simp only [exS,succS,push])
  obtain ⟨P,p,eP⟩ := makeGraph H ⟨D,d⟩ (PhysicalParentRow w a L W)
    (ex (both (pairF 1 2 0) (physicalParentRowF 3 4 5 6 2 0)))
    (push w (push a (push L fun _ => W))) (by intros; simp only [exS,andS,pairS,physicalParentRowS,push])
    (fun _ _ _ _ => trivial)
    (by rintro i ⟨ia,j,sj⟩; exact physicalParentRowExists H hw ha lad bank ia sj)
  have read (i Z k r m : V) (vz : val P i Z) :=
    physicalParentRead H (k := k) (r := r) (m := m) ((eP i Z).mp vz).2
  refine ⟨P,⟨p,?_,?_,space.omegaSlots⟩,read⟩
  · intro i j Z vz sj
    exact ⟨fun k r m r' m' h h' =>
      physicalParentUnique H hw lad space bank ((read i Z k r m vz).mp h)
        ((read i Z k r' m' vz).mp h'),
      fun k r m h => physicalParentTyped H hw lad bank sj ((read i Z k r m vz).mp h)⟩
  · intro i ia _
    refine ⟨bank.distinct,?_⟩
    intro n j ell nj se
    obtain ⟨e,ie,eg,_,_⟩ := bank.slots i n j ell ia nj se
    exact ⟨e,ie,eg⟩

theorem actualRawQuotientFromSpacedWords (H : ZF V) {w a L C E Q W : V} (hw : omega w)
    (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W) :
    ∃ P X R Y p, RawAddressLayout w a L W P ∧
      (∀ D, D ∈ X ↔ RawAddressData w a D) ∧ fam R (el a) ∧ graph p (el X) (el Y) ∧
      onto p (el Y) ∧ ∀ z, z ∈ Y ↔ cls (el X) (meet R a) z := by
  obtain ⟨P,lay,_⟩ := actualLayoutFromSpacedWords H hw ha lad space bank
  obtain ⟨X,_,_,_,_,_,_,R,Y,p,hX,_,_,_,_,hR,hp,_,ey,_⟩ := actualEvaluatedRawQuotient H hw ha lad t lay
  exact ⟨P,X,R,Y,p,lay,hX,hR,hp.1,hp.2.1,ey⟩

end IU4102.Native
