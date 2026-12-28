import StitchCoordinates1636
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
namespace Stitch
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

open Cosets (Layer)
namespace Power
variable (C : Power G I) (s : Cosets.Layer G)
def layer : Cosets.Layer C.H where
  K := C.all s
  central := C.central s
  br := C.br s
  df := C.brDF s
  left := by
    intro x y z
    apply C.ext
    intro i e
    simp only [C.br_at s e,C.times e,s.left]
  right := by
    intro x y z
    apply C.ext
    intro i e
    simp only [C.br_at s e,C.times e,s.right]
  range := by
    intro x y i e
    rw [C.br_at s e]
    exact s.range _ _
  kill := by
    intro x a y
    constructor
    · apply C.ext
      intro i e
      rw [C.br_at s e,C.one e,(s.kill _ (a _ e) _).1]
    apply C.ext
    intro i e
    rw [C.br_at s e,C.one e,(s.kill _ (a _ e) _).2]
end Power

namespace Image
variable (s : Cosets.Layer G) (q' : Cosets.Quot K' H)

def Factors := ∀ x y z w, q'.val x = q'.val y → q'.val z = q'.val w →
  q'.val (s.br x z) = q'.val (s.br y w)

theorem central : Central (q'.toArrow.image s.K) := by
  refine ⟨q'.toArrow.subgroup s.central.sub,?_,?_⟩
  · rintro _ ⟨x,a,rfl⟩ y
    obtain ⟨y,rfl⟩ := q'.onto y
    rw [←q'.times,←q'.times,s.central.center _ a]
  intro a b
  obtain ⟨x,rfl⟩ := q'.onto a
  obtain ⟨y,rfl⟩ := q'.onto b
  exact ⟨_,s.central.small x y,q'.comm x y⟩

def br (x y : Point H) := q'.val (s.br (q'.sectionAt x) (q'.sectionAt y))

variable {s q'}
theorem Factors.eq (p : Factors s q') (x y) :
    br s q' (q'.val x) (q'.val y) = q'.val (s.br x y) :=
  p _ _ _ _ (q'.back _) (q'.back _)

def layer (p : Factors s q') : Cosets.Layer H where
  K := q'.toArrow.image s.K
  central := central s q'
  br := br s q'
  df a b := q'.df (s.df (q'.lift_df a) (q'.lift_df b))
  left := by
    intro a b c
    obtain ⟨x,rfl⟩ := q'.onto a
    obtain ⟨y,rfl⟩ := q'.onto b
    obtain ⟨z,rfl⟩ := q'.onto c
    rw [←q'.times,p.eq,p.eq,p.eq,s.left,q'.times]
  right := by
    intro a b c
    obtain ⟨x,rfl⟩ := q'.onto a
    obtain ⟨y,rfl⟩ := q'.onto b
    obtain ⟨z,rfl⟩ := q'.onto c
    rw [←q'.times,p.eq,p.eq,p.eq,s.right,q'.times]
  range := fun _ _ => ⟨_,s.range _ _,rfl⟩
  kill := by
    rintro _ ⟨x,h,rfl⟩ a
    obtain ⟨y,rfl⟩ := q'.onto a
    rw [p.eq,p.eq,(s.kill _ h y).1,(s.kill _ h y).2,q'.toArrow.one]
    exact ⟨rfl,rfl⟩

theorem factors_of_sub (e : Included K' s.K) (q' : Cosets.Quot K' H) : Factors s q' := by
  intro x y z w u v
  exact congrArg q'.val (s.descend (e _ ((q'.eq_iff _ _).mp u)) (e _ ((q'.eq_iff _ _).mp v)))
end Image
end Stitch
end Interval
end IU1636.Relative
