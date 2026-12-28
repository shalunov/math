import IU4101InternalVirtualLimitRoster
import IU4102FixedLimitInjective
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4102.Native
universe u
variable {V : Type u} [Membership V V]

theorem path_ground_injective (H : ZF V) {w A g b b' p : V}
    (t : NaturalTrack w A g b p) (t' : NaturalTrack w A g b' p) : b = b' :=
  graphValUnique H t.2.1 t'.2.1 (fun i x => (t.2.2 i x).trans (t'.2.2 i x).symm)

theorem actual_limit_ground_path_schedule (H : ZF V)
    {w a A L C E Q W R i g b b' p p' x y : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (li : lim i) (hR : fam R (el i))
    (good : ∀ j f, val R j f → RankedRoster w C j f)
    (bank : PhysicalWordBijections w a L W)
    (dom : ∀ k, LadderDomain L i k ↔ k ∈ w)
    (distinct : ∀ n r t, rel L i n r → val R r t → DistinctNodes E r t)
    (px : PathOutput w L W R i p x) (py : PathOutput w L W R i p' y)
    (tx : NaturalTrack w A g b p) (ty : NaturalTrack w A g b' p') :
    rel E i x y → b = b' := by
  intro e
  have pathEq : p = p' := (fixedLimitPathExact H hw ha lad tw ia li hR good bank dom
    distinct tx.1 ty.1 px py).mp e
  subst p'
  exact path_ground_injective H tx ty

theorem sectionTrack_injective_path (H : ZF V) {w A s b p q : V}
    (l : SectionTrack w A s b p) (r : SectionTrack w A s b q) : p = q :=
  graphValUnique H l.1 r.1 (fun i n => (l.2.2 i n).trans (r.2.2 i n).symm)

theorem actual_limit_ground_path_iff (H : ZF V)
    {w a A L C E Q W R i g s b b' p p' x y : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (li : lim i) (hR : fam R (el i))
    (good : ∀ j f, val R j f → RankedRoster w C j f)
    (bank : PhysicalWordBijections w a L W)
    (dom : ∀ k, LadderDomain L i k ↔ k ∈ w)
    (distinct : ∀ n r t, rel L i n r → val R r t → DistinctNodes E r t)
    (gm : maps g w A) (back : ∀ x n : V, val s x n → val g n x)
    (px : PathOutput w L W R i p x) (py : PathOutput w L W R i p' y)
    (tx : SectionTrack w A s b p) (ty : SectionTrack w A s b' p') :
    rel E i x y ↔ b = b' := by
  have e := fixedLimitPathExact H hw ha lad tw ia li hR good bank dom
    distinct tx.1 ty.1 px py
  constructor
  · exact actual_limit_ground_path_schedule H hw ha lad tw ia li hR good bank dom
      distinct px py (sectionTrack_read gm back tx) (sectionTrack_read gm back ty)
  · rintro rfl
    exact e.mpr (sectionTrack_injective_path H tx ty)

end IU4101InternalCollapse
