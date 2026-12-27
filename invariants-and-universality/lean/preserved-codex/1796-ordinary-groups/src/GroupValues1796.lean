import SameCube1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

abbrev pt (H : FilterOn M Cube.Condition.{u}) (x : Points G d) := read H x.raw
abbrev car (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) := read H D.carrier
abbrev ids (M : Hull.{u}) := Trace M Label.{u}
abbrev slot (i : ids M) := key M i.val
abbrev nb (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) (i : ids M) :=
  read H (D.U i.val)

variable (l : Linked H m)
include l

theorem reps (d : Local M D) : Spans (car H D) (fun x : Points G d => pt H x) := by
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,u,e⟩ := as_name l d.car hz
    exact ⟨Points.make d x hx u,e.trans ((equal l (Points.owned _) hx).mpr
      (Points.raw_make d x hx u)).symm⟩
  · rintro ⟨x,e⟩
    exact (PSet.Mem.congr_left e).mpr ((member l x.owned d.car).mpr x.full)

theorem unique (d : Local M D) : Distinct (fun x : Points G d => pt H x) :=
  fun _ _ h => Points.ext ((equal l (Points.owned _) (Points.owned _)).mp h)

theorem read_unit (d : Local M D) :
    (pt H (1 : Points G d)).Equiv (read H D.unit) :=
  (equal l (Points.owned _) d.one).mpr Points.unit

theorem read_mul (x y : Points G d) :
    (pt H (x*y)).Equiv (read H (D.prod x.raw y.raw)) :=
  (equal l (Points.owned _) (d.mul _ x.owned _ y.owned)).mpr (Points.mul x y)

theorem read_inv (x : Points G d) :
    (pt H x⁻¹).Equiv (read H (D.inv x.raw)) :=
  (equal l (Points.owned _) (d.inv _ x.owned)).mpr (Points.inv x)

theorem read_nb (i : ids M) (x : Points G d) : pt H x ∈ nb H D i ↔ x ∈ Points.U G d i :=
  member l x.owned (d.test _ i.property)

theorem nb_sub (d : Local M D) (b : Based D) (i : ids M) : nb H D i ⊆ car H D := by
  apply PSet.subset_iff.mpr
  intro z hz
  obtain ⟨w,hw,t,e⟩ := as_name l (d.test _ i.property) hz
  exact (PSet.Mem.congr_left e).mpr ((member l hw d.car).mpr (G.mono (b.2.1 i.val w) t))

theorem product_range (a : Local M A) (d : Local M D) :
    Spans (read H (Internal.product A.carrier D.carrier))
      (both (fun x : Points G a => pt H x) (fun y : Points G d => pt H y)) := by
  intro z
  rw [read,l.product_mem a.car d.car]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨i,ei⟩ := (reps l a x).mp hx
    obtain ⟨j,ej⟩ := (reps l d y).mp hy
    exact ⟨(i,j),e.trans (pairSet_congr ei ej)⟩
  · rintro ⟨⟨i,j⟩,e⟩
    exact ⟨_,(reps l a).mem i,_,(reps l d).mem j,e⟩

theorem slot_unique (ac : Access G Label.{u}) : Distinct (slot (M := M)) := by
  intro i j e
  apply Subtype.ext
  apply Raw.label_inj
  apply check_inj (G := G)
  apply (equal l (ac.key _ i.property) (ac.key _ j.property)).mp
  simpa only [slot,Ordinary.key,read,keyName,eval_check] using e

omit l in
theorem slot_range (M : Hull.{u}) : Spans (axisSet M Label.{u}) (slot (M := M)) := by
  intro z
  rw [axis_mem]
  exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩,fun ⟨i,e⟩ => ⟨i.val,i.property,e⟩⟩

end IU1796.OrdinaryGroups
