import IU8101PGenerate
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J G μ U x : M.obj}

theorem tail_sub (a : Split M I J) : M.sub J M.omega := fun i h => ((a.2 i).mp h).1

def mask (M : Model.{u}) (X I G : M.obj) :=
  tab M M.omega fun i => if M.mem i I then read M G i else read M X i

theorem mask_spec (X I G : M.obj) :
    On M M.omega (mask M X I G) ∧ ∀ i : N M,
    read M (mask M X I G) i.v = if M.mem i.v I then read M G i.v else read M X i.v := by
  have d := V.root M
  have e := tab_spec M.omega (V.ite (d.mem (V.const I)) ((V.const G).rd d) ((V.const X).rd d))
  exact ⟨e.1,fun i => e.2 _ i.ok⟩

theorem mask_factors (g : Factors M X Dm M.omega G) (I : M.obj) :
    Factors M X Dm I (mask M X I G) := by
  refine ⟨(mask_spec _ _ _).1,fun i => ?_,fun i h => by rw [(mask_spec _ _ _).2,ite_eq_right h]⟩
  rw [(mask_spec _ _ _).2]
  by_cases h : M.mem i.v I
  · rw [ite_eq_left h];exact g.2.1 _
  rw [ite_eq_right h]
  exact open_event (fun _ b => b) (fun _ _ => ⟨0,fun y _ => y.property⟩)

theorem mask_rect (X I G : M.obj) (n : N M) : rect M X I (mask M X I G) n = rect M X I G n := by
  apply M.ext
  intro z
  rw [rect_spec,rect_spec]
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [(mask_spec _ _ _).2,ite_eq_left hi]

theorem restricted_rect (p : Codes M X Dm C R) (g : Factors M X Dm M.omega G) (I : M.obj) (n : N M) :
    Event (piChart M X Dm I) (rect M X I G n) := by
  rw [←mask_rect]
  exact rect_borel p (mask_factors g I) n

theorem patch_rect (a : Split M I J) (hx : M.mem x (Part M X I))
    {y : M.obj} (hy : M.mem y (Part M X J)) (G : M.obj) (n : N M) :
    M.mem (patch M I y x) (rect M X M.omega G n) ↔
      M.mem x (rect M X I G n) ∧ M.mem y (rect M X J G n) := by
  rw [rect_spec,rect_spec,rect_spec,and_iff_right hx,and_iff_right hy,
    and_iff_right (join_product a hx hy).1]
  have e := (patch_spec M I y x).2
  constructor
  · intro h
    constructor
    · intro i l hi
      have b := h i l i.ok
      rwa [e _ i.ok,ite_eq_left hi] at b
    intro i l hi
    have b := h i l i.ok
    rwa [e _ i.ok,ite_eq_right ((a.2 _).mp hi).2] at b
  rintro ⟨b,c⟩ i l hi
  rw [e _ hi]
  by_cases h : M.mem i.v I
  · rw [ite_eq_left h];exact b _ l h
  rw [ite_eq_right h]
  exact c _ l ((a.2 _).mpr ⟨hi,h⟩)

theorem section_rect (a : Split M I J) (hx : M.mem x (Part M X I)) (G : M.obj) (n : N M) :
    sectionAt M X I J (rect M X M.omega G n) x =
      if M.mem x (rect M X I G n) then rect M X J G n else M.empty := by
  apply M.ext
  intro y
  rw [section_spec]
  by_cases h : M.mem x (rect M X I G n)
  · rw [ite_eq_left h]
    exact ⟨fun ⟨b,t⟩ => ((patch_rect a hx b G n).mp t).2,
      fun t => ⟨((rect_spec _ _ _ _ _).mp t).1,
        (patch_rect a hx ((rect_spec _ _ _ _ _).mp t).1 G n).mpr ⟨h,t⟩⟩⟩
  rw [ite_eq_right h]
  exact iff_of_false (fun ⟨b,t⟩ => h ((patch_rect a hx b G n).mp t).1) (M.empty_spec _)

theorem section_event (p : Codes M X Dm C R) (a : Split M I J)
    (e : Event (piChart M X Dm M.omega) U) (hx : M.mem x (Part M X I)) :
    Event (piChart M X Dm J) (sectionAt M X I J U x) := by
  obtain ⟨_,_,f⟩ := section_table p a e.2
  obtain ⟨b,k⟩ := f x hx
  have r := M.ext _ _ fun y => (k y).trans (section_spec _ _ _ _ _ _ _).symm
  exact ⟨fun _ h => ((section_spec _ _ _ _ _ _ _).mp h).1,r ▸ b⟩

def mass (M : Model.{u}) (X I J μ U x : M.obj) :=
  read M μ (sectionAt M X I J U x)

theorem vMass (X I J μ : M.obj) {U x : Γ → M.obj} (e : V A U) (v : V A x) :
    V A (fun t => mass M X I J μ (U t) (x t)) :=
  (V.const μ).rd (vPart (V.const _) ((patchV I v.up.up (V.last _)).mem e.up.up))

theorem mass_internal (X I J μ U : M.obj) : Internal M (mass M X I J μ U) :=
  fun v => vMass _ _ _ _ (V.const _) v

theorem rect_levels (p : Codes M X Dm C R) (a : Split M I J)
    (m : ChartLaw (piChart M X Dm J) μ) (g : Factors M X Dm M.omega G) (n : N M) :
    Levels (piChart M X Dm I) (mass M X I J μ (rect M X M.omega G n)) := by
  intro i
  have t := (test_of_borel ((V.root M).mem (V.const (rect M X I G n)))
    (C:=piChart M X Dm I) (restricted_rect p g I n).2).and
    (test_const _ (M.mem i.v (read M μ (rect M X J G n))))
  apply Test.borel (P:=fun z => M.mem i.v (mass M X I J μ (rect M X M.omega G n) z))
  apply t.on_chart ((V.const _).mem (vMass _ _ _ _ (V.const _) (V.root M)))
  intro x
  change Pt M (Part M X I) at x
  dsimp only [piChart]
  unfold mass
  rw [section_rect a x.property]
  by_cases h : M.mem x.val (rect M X I G n)
  · rw [ite_eq_left h,and_iff_right h]
  rw [ite_eq_right h,m.empty]
  exact iff_of_false (fun k => h k.1) (M.empty_spec _)

end IU8101.FO.Probability
