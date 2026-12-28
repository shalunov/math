import IU4102SignedNear
import IU4102NearBasics
import IU4102NearTests
import IU4102InternalTests
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem DiagramTests.toCore (H : ZF V) {w X R I z o N T : V}
    (basis : Basic w X R)
    (fine : ∀ k x, k ∈ w → x ∈ X → ∃ j, j ∈ w ∧ row R j x ∧
      ∀ y, row R j y → Near w I z o N k x y)
    (bounded : ∀ j, j ∈ w → ∃ k, k ∈ w ∧ ∀ x y, x ∈ X → y ∈ X →
      Near w I z o N k x y → (row R j x ↔ row R j y))
    (tests : DiagramTests w I z o N X T) :
    ∃ D, Core w X R D ∧ ∀ x, x ∈ D ↔ x ∈ X ∧ Passes w T x := by
  obtain ⟨D,read⟩ := sep H X (Passes w T) (internalPassesF 1 2 0)
    (push w fun _ => T) (by intro; simp only [internalPassesS,push])
  have inside {j y : V} (hy : row R j y) : y ∈ X := by
    obtain ⟨U,jU,yU⟩ := hy
    exact (typed basis.1 jU).2 y yU
  refine ⟨D,⟨fun x dx => ((read x).mp dx).1,T,⟨?_,tests.2⟩,?_,read⟩,read⟩
  · intro p pt
    obtain ⟨k,U,kw,hU,kv⟩ := tests.1 p pt
    exact ⟨k,U,kw,hU.1,kv⟩
  intro k kw
  constructor
  · rintro x ⟨U,ku,xu⟩
    obtain ⟨ux,op,_⟩ := (typed tests ku).2
    obtain ⟨l,lw,stay⟩ := op x xu
    obtain ⟨j,jw,jx,near⟩ := fine l x lw (ux x xu)
    exact ⟨j,jw,jx,fun y jy => ⟨U,ku,stay y (inside jy) (near y jy)⟩⟩
  rintro j jw ⟨x,jx⟩
  obtain ⟨l,lw,fixed⟩ := bounded j jw
  obtain ⟨U,ku⟩ := total tests kw
  obtain ⟨y,hy,close,yu⟩ := (typed tests ku).2.2.2 x l (inside jx) lw
  exact ⟨y,(fixed x y (inside jx) hy close).mp jx,U,ku,yu⟩

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift
open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis
attribute [local instance] instModelMem

theorem signedCore {M : Model.{u}} (P : RawPlan M) {C R I z o N e p T : M.obj}
    (basis : Refined P C R) (num : PairNumbering M.omega I z o)
    (bank : ColumnBank M.omega P.a I z o e N)
    (chart : PhysicalChart M.omega P.a I z o N P.X p)
    (tests : DiagramTests M.omega I z o N P.X T) :
    ∃ D, Core M.omega P.X R D ∧ ∀ x, M.mem x D ↔ M.mem x P.X ∧ Passes M.omega T x := by
  have obs : RawObservations M.omega P.a P.X P.O P.J P.S P.z P.u P.v P.t :=
    ⟨P.places,P.old,P.old_rows⟩
  have single := fun (j : M.obj) (jw : M.mem j M.omega) => obs.singleControlled (j := j) P.H P.hw num bank chart jw
  apply tests.toCore P.H basis.basic _ (signedNear P basis single)
  intro k x kw hx
  refine obs.nearBasic P.H P.hw num bank chart basis.basic ?_ ?_ kw hx
  · intro i iw
    let n : IU823FO.N M := ⟨i,iw⟩
    exact ⟨⟨_,(singleWord (positiveCode n)).ok,fun y => (basis.single n y).1⟩,
      ⟨_,(singleWord (negativeCode n)).ok,fun y => (basis.single n y).2⟩⟩
  intro i j iw jw
  let l : IU823FO.N M := ⟨i,iw⟩
  let r : IU823FO.N M := ⟨j,jw⟩
  exact ⟨_,(joinWord l r).ok,basis.join l r⟩

#print axioms DiagramTests.toCore
#print axioms signedCore
end IU4102.Native
