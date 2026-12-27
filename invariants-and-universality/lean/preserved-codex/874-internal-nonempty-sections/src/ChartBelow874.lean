import ChartAdd874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
open IU862.Native.Iteration.Raw
include z

omit z in
theorem sm_lift (t : B.mem x (translatedFamily B)) :
    IU.SmallTests.PositiveAt (coinGraph B μ) x y s ↔
      B.mem (B.ordered y s) (liftCut B (read B μ (pull B x))) := by
  constructor
  · rintro ⟨u,h,k⟩
    rw [← (read_coin h).2]
    exact sm_get.mp k
  · exact fun h => ⟨_,sm_app.mp ((lawLift_app μ t _).mpr rfl),sm_get.mpr h⟩

omit z in
theorem lift_union (x g : B.obj) :
    B.mem x (liftCut B (UnionValues B g)) ↔
      ∃ i : N B, B.mem x (liftCut B (read B g i.v)) := by
  constructor
  · intro h
    obtain ⟨p,q,u,b,v⟩ := (liftCut_spec _ _).mp h
    obtain ⟨i,h'⟩ := (unionValues_spec _ _).mp b
    exact ⟨i,(liftCut_spec _ _).mpr ⟨p,q,u,h',v⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨p,q,u,b,v⟩ := (liftCut_spec _ _).mp h
    exact (liftCut_spec _ _).mpr ⟨p,q,u,(unionValues_spec _ _).mpr ⟨i,b⟩,v⟩

theorem exact_below (f : NativeFair B μ)
    (p : IU.SmallTests.MapTo g B.omega (translatedFamily B)) (q : IU.SmallTests.Increasing g)
    (u : IU.SmallTests.SeqUnion T g B.omega) :
    B.mem T (translatedFamily B) ∧
    read B μ (pull B T) = UnionValues B (Values B μ (lawLiftRows B g)) := by
  have a := graph_iff.mp ((code_graph z).mpr ((sm_map z).mp p))
  have e := lawLiftRows_union a (code_union.mpr u)
  have g' := lawLiftRows_maps (translated_borel B)
    (fun x t => ((translated_spec x).mp (((translated_borel B).2 _).mpr t)).2) a
  have r (i : N B) : IU.SmallTests.Get g i.v (read B g i.v) :=
    sm_get.mpr ((a.1 _).mpr ⟨_,i.ok,rfl⟩)
  have inc : Increasing B (lawLiftRows B g) := by
    intro i j h
    rw [lawLiftRows_read,lawLiftRows_read]
    rcases h with rfl|h
    · exact fun _ => id
    · intro x m
      obtain ⟨c,t⟩ := (pull_spec _ _).mp m
      exact (pull_spec _ _).mpr ⟨c,q _ _ _ _ h (r i) (r j) _ t⟩
  have b := (actualBorel_sigma B).2.2.2 _ g'
  rw [e] at b
  have d : B.mem T (translatedFamily B) := by
    apply (translated_spec _).mpr
    refine ⟨?_,b⟩
    intro x t
    obtain ⟨i,A,_,m,h⟩ := (u x).mp t
    exact ((translated_spec A).mp (p.range m)).1 _ h
  refine ⟨d,?_⟩
  have v := probability_continuity_below f.1 _ _ g' b inc (by
    intro x
    rw [← e,rosterUnion_spec]
    exact and_iff_right_of_imp (by
      rintro ⟨i,h⟩
      exact ((actualBorel_spec _).mp (g'.2 _ i.ok)).1 _ h))
  apply cutSup_unique v
  apply bounded_cuts_supremum
  intro i
  rw [values_read]
  exact f.1.1.2 _ (g'.2 _ i.ok)

#print axioms sm_lift
#print axioms lift_union
#print axioms exact_below
end IU874.Link
