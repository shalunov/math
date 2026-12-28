import RelayOmegaIterationCoherenceNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def InternalEquiv (V : ZFCModel.{0}) (P R : V.obj) :=
  (∀ x, V.mem x P → V.atPair R x x) ∧
  (∀ x y, V.mem x P → V.mem y P → V.atPair R x y → V.atPair R y x) ∧
  ∀ x y z, V.mem x P → V.mem y P → V.mem z P → V.atPair R x y → V.atPair R y z → V.atPair R x z

def ClassRead (V : ZFCModel.{0}) (P R x A : V.obj) :=
  ∀ y, V.mem y A ↔ V.mem y P ∧ V.atPair R x y

/-- Actual quotient by an actual equivalence relation in the original
interpreted ZFC model. It is not Lean's external Quot type. -/
theorem internal_relation_quotient {P R : V.obj} (eqv : InternalEquiv V P R) :
    ∃ U f, V.Map f P U ∧ V.Onto f P U ∧
      (∀ x, V.mem x P → ClassRead V P R x (V.app f x)) ∧
      (∀ x y, V.mem x P → V.mem y P →
        (V.app f x = V.app f y ↔ V.atPair R x y)) := by
  obtain ⟨U,u⟩ := V.cut (V.power P) (push P (V.env R))
    (fun q => ∃ x, V.mem x (q 1) ∧ ClassRead V (q 1) (q 2) x (q 0))
    (by unfold ClassRead; sets16410)
  change ∀ A, V.mem A U ↔ V.mem A (V.power P) ∧ ∃ x, V.mem x P ∧ ClassRead V P R x A at u
  obtain ⟨F,r⟩ := V.relate P U (push P (V.env R))
    (fun q => ClassRead V (q 2) (q 3) (q 0) (q 1)) (by unfold ClassRead; sets16410)
  change V.Rel P U F (ClassRead V P R) at r
  obtain ⟨m,read⟩ := r.map (by
    intro x xp
    obtain ⟨A,a⟩ := V.cut P (push R (V.env x)) (fun q => V.atPair (q 1) (q 2) (q 0)) (by sets16410)
    change ClassRead V P R x A at a
    have ap := (V.laws.power_spec _ _).mpr (fun y hy => ((a y).mp hy).1)
    exact ⟨A,(u _).mpr ⟨ap,x,xp,a⟩,a,fun B _ b =>
      V.laws.ext _ _ (fun y => (b _).trans (a _).symm)⟩)
  refine ⟨U,F,m,?_,read,?_⟩
  · intro A au
    obtain ⟨_,x,xp,ar⟩ := (u _).mp au
    exact ⟨x,xp,map_at m ((r.2 _ _ xp au).mpr ar)⟩
  · intro x y xp yp
    constructor
    · intro e
      have ry := (read _ yp _).mpr ⟨yp,eqv.1 _ yp⟩
      exact ((read _ xp _).mp (e.symm ▸ ry)).2
    · intro xy
      apply V.laws.ext
      intro z
      have swap : (V.mem z P ∧ V.atPair R x z) ↔ (V.mem z P ∧ V.atPair R y z) :=
        and_congr_right fun zp =>
          ⟨fun xz => eqv.2.2 _ _ _ yp xp zp (eqv.2.1 _ _ xp yp xy) xz,
            fun yz => eqv.2.2 _ _ _ xp yp zp xy yz⟩
      exact (read _ xp _).trans (swap.trans (read _ yp _).symm)

/-- A genuinely represented congruent relation descends to the model
quotient without assuming a ready membership graph on the quotient. -/
theorem relation_descends_to_internal_quotient {P R L : V.obj}
    (eqv : InternalEquiv V P R)
    (congr : ∀ x x' y y', V.mem x P → V.mem x' P → V.mem y P → V.mem y' P →
      V.atPair R x x' → V.atPair R y y' → (V.atPair L x y ↔ V.atPair L x' y')) :
    ∃ U f μ, V.Map f P U ∧ V.Onto f P U ∧
      (∀ x y, V.mem x P → V.mem y P → (V.app f x = V.app f y ↔ V.atPair R x y)) ∧
      (∀ x y, V.mem x P → V.mem y P → (V.atPair μ (V.app f x) (V.app f y) ↔ V.atPair L x y)) := by
  obtain ⟨U,f,ff,onto,_,iff⟩ := internal_relation_quotient eqv
  obtain ⟨J,j⟩ := V.relate U U (push P (push f (V.env L)))
    (fun s => ∃ x y, V.mem x (s 2) ∧ V.mem y (s 2) ∧ V.atPair (s 3) x (s 0) ∧
      V.atPair (s 3) y (s 1) ∧ V.atPair (s 4) x y) (by sets16410)
  change V.Rel U U J (fun u v => ∃ x y, V.mem x P ∧ V.mem y P ∧
    V.atPair f x u ∧ V.atPair f y v ∧ V.atPair L x y) at j
  refine ⟨U,f,J,ff,onto,iff,?_⟩
  intro x y xp yp
  refine (j.2 _ _ (ff.2 _ xp).1 (ff.2 _ yp).1).trans ⟨?_,?_⟩
  · rintro ⟨x',y',xp',yp',fx',fy',ll⟩
    have a := (iff _ _ xp' xp).mp (map_at ff fx')
    have b := (iff _ _ yp' yp).mp (map_at ff fy')
    exact (congr _ _ _ _ xp' xp yp' yp a b).mp ll
  · intro ll
    exact ⟨x,y,xp,yp,(ff.2 _ xp).2,(ff.2 _ yp).2,ll⟩

end IU13B2.Dyadic.InternalTree.Loom
