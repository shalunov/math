import IU8101PFubiniBounds
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ E : M.obj}

theorem whole_event (X Dm I : M.obj) : Event (piChart M X Dm I) (Part M X I) :=
  open_event (fun _ b => b) (fun _ _ => ⟨0,fun x _ => x.property⟩)

theorem pi_full_iff (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm I) ν) (e : Event (piChart M X Dm I) E) :
    read M ν E = CutOne M ↔ read M ν (ClopenDiff M (Part M X I) E) = M.empty := by
  have b := whole_event X Dm I
  have t := pi_diff p a m b e e.1
  have d := diff_event b e
  have k : read M ν (Part M X I) = CutOne M := m.one
  rw [k] at t
  constructor
  · intro h
    apply bounded_cancel (m.cuts _ d) (numerical_zero M) (m.cuts _ e)
      (pi_bound p a m d) (fun _ z => (M.empty_spec _ z).elim) (pi_bound p a m e)
    rw [←t,cutAdd_comm (numerical_zero M) (m.cuts _ e),cut_add_zero (m.cuts _ e),h]
  intro h
  rwa [h,cutAdd_comm (numerical_zero M) (m.cuts _ e),cut_add_zero (m.cuts _ e),eq_comm] at t

theorem pi_complement (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm I) ν) (e : Event (piChart M X Dm I) E) :
    read M ν (ClopenDiff M (Part M X I) E) = CutOne M ↔ read M ν E = M.empty := by
  have b : ClopenDiff M (Part M X I) (ClopenDiff M (Part M X I) E) = E := by
    apply M.ext
    intro x
    rw [clopenDiff_spec,clopenDiff_spec]
    have h := e.1 x
    tauto
  rw [pi_full_iff p a m (diff_event (whole_event _ _ _) e),b]

theorem section_top (a : Split M I J) {x : M.obj} (b : M.mem x (Part M X I)) :
    sectionAt M X I J (Part M X M.omega) x = Part M X J :=
  M.ext _ _ fun _ => (section_spec _ _ _ _ _ _ _).trans
    ⟨And.left,fun h => ⟨h,(join_product a b h).1⟩⟩

theorem level_cover (p : Codes M X Dm C R) (a : Split M I J)
    (t : ChartLaw (piChart M X Dm J) ζ) (e : Event (piChart M X Dm M.omega) E) :
    ∃ G, (∀ i : N M, read M G i.v = layer M X I J ζ (Part M X I) E i.v) ∧
      Joins M G (positiveHeads M X I J ζ E) := by
  let G := tab M M.omega fun i => layer M X I J ζ (Part M X I) E i
  have v : V (base M) (fun i => layer M X I J ζ (Part M X I) E i) := by
    apply vPart (V.const _)
    exact (V.root M).up.up.mem (mass_internal _ _ _ _ _ (V.last _))
  have r (i : N M) : read M G i.v = layer M X I J ζ (Part M X I) E i.v := (tab_spec _ v).2 _ i.ok
  refine ⟨G,r,fun x => ?_⟩
  rw [(section_law_graph p a t e).2.2]
  simp only [r,layer_spec]
  exact ⟨fun ⟨h,y,k⟩ => ⟨⟨y,as_num (mass_bounds p a t e ⟨x,h⟩).1 k⟩,h,k⟩,
    fun ⟨_,h,k⟩ => ⟨h,_,k⟩⟩

theorem positive_implies_joint (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E)
    (b : PositiveCut M (read M ξ (positiveHeads M X I J ζ E))) : PositiveCut M (read M ν E) := by
  obtain ⟨G,r,j⟩ := level_cover p a t.1 e
  have g (i : N M) : Event (piChart M X Dm I) (read M G i.v) := by
    rw [r];exact layer_event p a t.1 e (whole_event _ _ _) i
  obtain ⟨i,y⟩ := (pi_union_positive ad p s a.1 h g (section_law_graph p a t.1 e).2.1 j).mp b
  have v : ∃ x, M.mem x (read M G i.v) := by
    by_contra l
    have w : read M G i.v = M.empty := M.ext _ _ fun x =>
      iff_of_false (fun k => l ⟨x,k⟩) (M.empty_spec _)
    rw [positive_iff,w,h.1.empty] at y
    exact y rfl
  obtain ⟨x,u⟩ := v
  rw [r,layer_spec] at u
  have z := qCode_read (((numerical_cut_spec _).mp (mass_bounds p a t.1 e ⟨x,u.1⟩).1).1 _ u.2)
  let q := qRead M i.v
  have d := rationalCut_mem q
  have l := fubini_lower ad p s a m h t e _ (g i) _ d (by
    intro x hx k hk
    rw [r,layer_spec] at hx
    have w : cutHas (mass M X I J ζ E x) q := by rw [cutHas,z];exact hx.2
    obtain ⟨v',u'⟩ := (rationalCut_spec _ _).mp hk
    have o := numerical_cut_down (mass_bounds p a t.1 e ⟨x,hx.1⟩).1 w u'
    rwa [cutHas,qCode_read v'] at o)
  obtain ⟨k,u'⟩ := (mul_positive (h.1.cuts _ (g i)) d).mpr
    ⟨y,_,(rationalCut_has q (qHalf q)).mpr (q_half_lt _)⟩
  exact ⟨k,pi_mono p (fun _ c => c) m.1 (portion_event a.1 (g i) e) e
    (fun _ w => ((portion_spec _ _ _ _ _).mp w).2) k (l k u')⟩

theorem fubini_positive (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) : Detects M X I J ν ξ ζ E := by
  refine ⟨fun y => ?_,positive_implies_joint ad p s a m h t e⟩
  by_contra b
  rw [positive_iff,not_not] at b
  have u := (section_law_graph p a t.1 e).2
  have f := diff_event (whole_event _ _ _) u.1
  have o := diff_event (whole_event _ _ _) e
  have l := fubini_lower ad p s a m h t o _ f _ (cutOne_mem M) (by
    intro x hx
    obtain ⟨k,j⟩ := (clopenDiff_spec _ _ _).mp hx
    have z : ¬ PositiveCut M (read M ζ (sectionAt M X I J E x)) := fun r => j ((u.2 _).mpr ⟨k,r⟩)
    rw [positive_iff,not_not] at z
    rw [mass,section_diff,section_top a k,(pi_complement p (tail_sub a) t.1 (section_event p a e k)).mpr z]
    exact fun _ w => w)
  rw [(pi_complement p a.1 h.1 u.1).mpr b,cut_mul_one (cutOne_mem M)] at l
  have d := pi_mono p (fun _ c => c) m.1 (portion_event a.1 f o) o
    (fun _ w => ((portion_spec _ _ _ _ _).mp w).2)
  have k := pi_bound p (fun _ c => c) m.1 o
  exact (positive_iff _).mp y ((pi_complement p (fun _ c => c) m.1 e).mp
    (M.ext _ _ fun z => ⟨k z,fun j => d _ (l _ j)⟩))

end IU8101.FO.Probability
