import FixedSuccessor
import FirstTraceMaster
import Mathlib.SetTheory.ZFC.Basic
/-! The transitive image comes from membership recursion. This requires
external well-foundedness, which is not a consequence of internal Foundation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

noncomputable def collapse (w : WellFounded M.mem) : M.obj → ZFSet.{0} :=
  w.fix (C := fun _ => ZFSet.{0}) fun x prev =>
    ZFSet.range (fun y : {y // M.mem y x} => prev y.val y.property)

theorem members (w : WellFounded M.mem) (x : M.obj) (t : ZFSet.{0}) :
    t ∈ collapse w x ↔ ∃ y, M.mem y x ∧ collapse w y = t := by
  conv_lhs => rw [collapse,WellFounded.fix_eq,ZFSet.mem_range]
  exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,h⟩,fun ⟨y,k,h⟩ => ⟨⟨y,k⟩,h⟩⟩

theorem faithful (w : WellFounded M.mem) : Function.Injective (collapse w) := by
  intro x
  induction x using w.induction with
  | _ a ih =>
  intro b h
  apply M.laws.ext
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz,t⟩ := (members w b _).mp
      (h ▸ (show collapse w y ∈ collapse w a from (members w _ _).mpr ⟨y,hy,rfl⟩))
    exact (ih y hy t.symm).symm ▸ hz
  · intro hy
    obtain ⟨z,hz,t⟩ := (members w a _).mp
      (h.symm ▸ (show collapse w y ∈ collapse w b from (members w _ _).mpr ⟨y,hy,rfl⟩))
    exact ih z hz t ▸ hz

theorem mem_iff (w : WellFounded M.mem) (x y : M.obj) :
    collapse w x ∈ collapse w y ↔ M.mem x y :=
  (members w _ _).trans ⟨fun ⟨_,h,e⟩ => faithful w e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem pair (w : WellFounded M.mem) (x y : M.obj) :
    collapse w (M.pair x y) = ({collapse w x,collapse w y} : ZFSet.{0}) := by
  apply ZFSet.ext
  intro t
  rw [members,ZFSet.mem_pair]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ((M.laws.pair_spec _ _ _).mp h).imp (congrArg _) (congrArg _)
  · rintro (rfl|rfl)
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem ordered (w : WellFounded M.mem) (x y : M.obj) :
    collapse w (M.ordered x y) = ZFSet.pair (collapse w x) (collapse w y) := by
  change collapse w (M.pair (M.pair x x) (M.pair x y)) = _
  rw [pair,pair,pair,ZFSet.pair_eq_singleton]
  rfl

theorem collapse_inclusion (w : WellFounded M.mem) (v : WellFounded V.mem)
    (e : Inclusion M V) (x : M.obj) : collapse v (e.j x) = collapse w x := by
  induction x using w.induction with
  | _ a ih =>
  apply ZFSet.ext
  intro t
  rw [members,members]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp hz
    exact ⟨y,hy,(ih y hy).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(e.mem _ _).mpr hy,ih _ hy⟩

theorem transitive_range (w : WellFounded M.mem) :
    ∀ x ∈ ZFSet.range (collapse w), ∀ t ∈ x, t ∈ ZFSet.range (collapse w) := by
  intro x hx t ht
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨y,_,rfl⟩ := (members w _ _).mp ht
  exact ZFSet.mem_range_self _

end IU13B2.Dyadic.Cross
