import IU13BGroundAtoms

namespace IU13B1.Ground
open IU16410 IU16410.ZFCModel IU13B1.Large
variable {M : ZFCModel.{0}}
set_option maxHeartbeats 1300000

def ClosedRel (M : ZFCModel.{0}) (n X Y U V H : M.obj) :=
  (∀ i j, M.mem i n → M.mem j n → ∀ D E,
    ((Atomic M U D i j True ∧ Atomic M V E i j True) ∨
     (Atomic M U D i j False ∧ Atomic M V E i j False)) → M.atPair H D E) ∧
  (∀ D E, M.atPair H D E → ∀ P Q, minus M U D P → minus M V E Q → M.atPair H P Q) ∧
  (∀ D E P Q, M.atPair H D E → M.atPair H P Q →
    ∀ L R, meet M D P L → meet M E Q R → M.atPair H L R) ∧
  (∀ i, M.mem i n → ∀ D E, M.atPair H D E → ∀ P Q,
    project M n X D i P → project M n Y E i Q → M.atPair H P Q)

theorem closed_iff {n X Y U V : M.obj} (a : codes M n X U) (b : codes M n Y V) (H : M.obj) :
    ClosedRel M n X Y U V H ↔ Closed M n X Y U V H := by
  constructor
  · rintro ⟨h,u,v,w⟩
    refine ⟨fun i j x y D E z => h i j x y D E ?_,u,v,w⟩
    simpa only [atomic_iff a x y,atomic_iff b x y] using z
  intro t
  refine ⟨fun i j x y D E z => t.atoms i j x y D E ?_,t.neg,t.conj,t.some⟩
  simpa only [atomic_iff a x y,atomic_iff b x y] using z

theorem bClosedRel (M : ZFCModel.{0}) (n X Y U V H : ℕ) :
    Both M (fun s => ClosedRel M (s n) (s X) (s Y) (s U) (s V) (s H))
      (fun s => ClosedRel (hull M) (s n) (s X) (s Y) (s U) (s V) (s H)) := by
  unfold ClosedRel
  repeat first | apply Both.atom | apply Both.pair | apply bAtomic | apply bMinus |
    apply bMeet | apply bProject | apply Both.conj | apply Both.disj | apply Both.imp | apply Both.every


def Through (M : ZFCModel.{0}) (n j s t : M.obj) :=
  ∀ i, M.mem i n → ∃ x y, M.atPair s i x ∧ M.atPair t i y ∧ M.atPair j x y

theorem through_iff {n X Y j s t : M.obj}
    (m : M.Map j X Y) (u : M.Map s n X) (v : M.Map t n Y) :
    Through M n j s t ↔ ∀ i, M.mem i n → M.app t i = M.app j (M.app s i) := by
  constructor
  · intro h i hi
    obtain ⟨x,y,r,p,q⟩ := h i hi
    rw [map_at v p,map_at u r,map_at m q]
  intro h i hi
  exact ⟨_,_,(u.2 _ hi).2,(v.2 _ hi).2,(h i hi).symm ▸ (m.2 _ (u.2 _ hi).1).2⟩

theorem bThrough (M : ZFCModel.{0}) (n j u t : ℕ) :
    Both M (fun s => Through M (s n) (s j) (s u) (s t))
      (fun s => Through (hull M) (s n) (s j) (s u) (s t)) := by
  unfold Through
  b1hull


def ElemRel (M : ZFCModel.{0}) (o X Y j : M.obj) :=
  (M.Map j X Y ∧ M.InjOn j X) ∧ ∀ n, M.mem n o → ∀ U V,
    codes M n X U → codes M n Y V → ∀ D E,
    (∀ H, ClosedRel M n X Y U V H → M.atPair H D E) →
    ∀ s t, M.mem s U → M.mem t V → Through M n j s t → (M.mem s D ↔ M.mem t E)

theorem elem_iff (X Y j : M.obj) :
    ElemRel M M.omega X Y j ↔ Elementary M X Y j := by
  unfold ElemRel Elementary
  rw [and_assoc]
  apply and_congr_right
  intro m
  apply and_congr_right
  intro _
  refine forall_congr' fun n => imp_congr_right fun _ => forall_congr' fun U =>
    forall_congr' fun V => imp_congr_right fun c => imp_congr_right fun d =>
    forall_congr' fun D => forall_congr' fun E => ?_
  simp only [closed_iff c d]
  refine imp_congr_right fun _ => forall_congr' fun s => forall_congr' fun t =>
    imp_congr_right fun a => imp_congr_right fun b => ?_
  rw [through_iff m ((c _).mp a) ((d _).mp b)]

theorem bElemRel (M : ZFCModel.{0}) (o X Y j : ℕ) :
    Both M (fun s => ElemRel M (s o) (s X) (s Y) (s j))
      (fun s => ElemRel (hull M) (s o) (s X) (s Y) (s j)) := by
  unfold ElemRel
  repeat first | apply Both.inject | apply Both.atom | apply Both.pair | apply bClosedRel |
    apply bCodes | apply bThrough | apply Both.conj | apply Both.iff | apply Both.imp | apply Both.every



end IU13B1.Ground
