import RecordsTruth1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Records
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion
variable {c' : Character s'.K D'} {u' : Coding s' c' X}

namespace Displays
variable (h : Displays u' m' r)
include h

theorem test : TableTest V m' r := by
  unfold TableTest
  rw [h.domain,h.zero]
  refine ⟨u'.mem _,?_,?_,?_⟩
  · intro x y a b
    obtain ⟨x,rfl⟩ := u'.onto _ a
    obtain ⟨y,rfl⟩ := u'.onto _ b
    rw [h.add,h.inverse,h.mul,h.neg]
    exact ⟨u'.mem _,u'.mem _,u'.mem _,rfl⟩
  · intro x a
    obtain ⟨x,rfl⟩ := u'.onto _ a
    rw [h.inverse,h.add,h.add,one_mul,inv_mul_cancel]
    exact ⟨rfl,rfl⟩
  intro x y z a b c
  obtain ⟨x,rfl⟩ := u'.onto _ a
  obtain ⟨y,rfl⟩ := u'.onto _ b
  obtain ⟨z,rfl⟩ := u'.onto _ c
  simp only [h.add,mul_assoc]

theorem linear : LinearTest V m' r := by
  unfold LinearTest
  rw [h.domain]
  intro x y z a b c
  obtain ⟨x,rfl⟩ := u'.onto _ a
  obtain ⟨y,rfl⟩ := u'.onto _ b
  obtain ⟨z,rfl⟩ := u'.onto _ c
  simp only [h.add,h.mul,s'.left,s'.right,and_self]

theorem central : CentralTest V m' r := by
  unfold CentralTest
  rw [h.domain,h.zero,u'.region_iff]
  refine ⟨s'.central.sub.one,?_⟩
  intro x y a b
  obtain ⟨x,rfl⟩ := u'.onto _ a
  obtain ⟨y,rfl⟩ := u'.onto _ b
  simp only [h.add,h.mul,h.comm,h.inverse,u'.region_iff]
  refine ⟨s'.range _ _,s'.central.small _ _,fun t => ⟨s'.central.sub.inv t,?_,?_,?_,
    fun e => s'.central.sub.times t e⟩⟩
  · rw [s'.central.center _ t]
  · rw [(s'.kill _ t _).1]
  rw [(s'.kill _ t _).2]

theorem tokenTest : TokenTest D' m' r := by
  unfold TokenTest
  rw [h.domain]
  intro x y a b
  obtain ⟨x,rfl⟩ := u'.onto _ a
  obtain ⟨y,rfl⟩ := u'.onto _ b
  rw [h.add,u'.region_iff,u'.region_iff,u'.value,u'.value,u'.value,Conjugation.atPoint]
  exact fun i j => congrArg Point.v (c'.times x y i j)

theorem kind (t : m'.Legal s') : KindTest V m' r := by
  cases m'
  · unfold KindTest
    rw [h.domain]
    intro x y a b
    obtain ⟨x,rfl⟩ := u'.onto _ a
    obtain ⟨y,rfl⟩ := u'.onto _ b
    exact (h.mul x y).trans ((congrArg u'.val (t x y)).trans (h.comm x y).symm)
  unfold KindTest
  rw [h.domain]
  intro x y a b
  obtain ⟨x,rfl⟩ := u'.onto _ a
  obtain ⟨y,rfl⟩ := u'.onto _ b
  rw [h.add,h.add,t x y]
end Displays

theorem enter (b : V.AtMost G.carrier V.omegaTwo) (c : Character s'.K D')
    (l : GoodAlphabet V m' L) (u : m'.Legal s') (a : m'.Models s' L E) :
    ∃ X, ∃ d : Coding s' c X, ∃ r, V.mem r (gallery D' m' L E) ∧ Displays d m' r := by
  obtain ⟨X,⟨d⟩⟩ := coding s' c b
  obtain ⟨r,e,h⟩ := d.table m'
  exact ⟨X,d,r,(gallery_iff ..).mpr ⟨e,h.domain.symm ▸ d.sub,h.test,h.linear,h.central,h.tokenTest,
    h.kind u,h.truth l a⟩,h⟩
end Records
end Interval
end IU1636.Relative
