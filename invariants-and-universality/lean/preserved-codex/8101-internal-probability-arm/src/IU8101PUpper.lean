import IU8101PCriterion
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ E H : M.obj}

theorem rational_sub {A : M.obj} (b : M.mem A (NumberCuts M)) {r : QPos M}
    (h : cutHas A r) : M.sub (RationalCut M r) A := by
  intro x k
  obtain ⟨u,l⟩ := (rationalCut_spec _ _).mp k
  have e := numerical_cut_down b h l
  rwa [cutHas,qCode_read u] at e

theorem sub_rational {A : M.obj} (b : M.mem A (NumberCuts M)) {r : QPos M}
    (h : ¬ cutHas A r) : M.sub A (RationalCut M r) := by
  intro x k
  have t := ((numerical_cut_spec _).mp b).1 _ k
  have y : cutHas A (qRead M x) := by rwa [cutHas,qCode_read t]
  refine (rationalCut_spec _ _).mpr ⟨t,?_⟩
  rcases q_trichotomy (qRead M x) r with z|z|z
  · exact z
  · exact (h ((numerical_cut_congr b z).mp y)).elim
  exact (h (numerical_cut_down b y z)).elim

theorem cylinder_value (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (b : Event (piChart M X Dm I) H) : read M ν (cylinder M X I H) = read M ξ H := by
  have e : cylinder M X I H = cross M X I J H (Part M X J) := by
    apply M.ext
    intro x
    rw [cylinder,back_spec (rest_internal _ _),cross_spec]
    exact and_congr_right fun k => (and_iff_left (rest_mem (tail_sub a) k)).symm
  have y : read M ζ (Part M X J) = CutOne M := t.1.one
  rw [e,independent p s a m h t b (whole_event _ _ _),y,cut_mul_one (h.1.cuts _ b)]

theorem charge_add (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) (b : Event (piChart M X Dm I) H) :
    read M ξ H = CutAdd M (read M ν (portion M X I H (ClopenDiff M (Part M X M.omega) E)))
      (read M ν (portion M X I H E)) := by
  have q : ClopenDiff M (cylinder M X I H) (portion M X I H E) =
      portion M X I H (ClopenDiff M (Part M X M.omega) E) := by
    apply M.ext
    intro x
    simp only [clopenDiff_spec,portion_spec,cylinder,back_spec (rest_internal M I)]
    tauto
  have d : M.sub (portion M X I H E) (cylinder M X I H) := fun _ k => ((tapeMeet_spec _ _ _).mp k).1
  have u := pi_diff p (fun _ y => y) m.1 (cylinder_event a.1 b) (portion_event a.1 b e) d
  rwa [q,cylinder_value p s a m h t b] at u

theorem upper_scale (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) (b : Event (piChart M X Dm I) H)
    (r : QPos M) (d : QLt (qOne M) r ∨ QEq (qOne M) r) :
    M.sub (read M ν (portion M X I H E)) (CutMul M (read M ξ H) (RationalCut M r)) := by
  have v := h.1.cuts _ b
  have u := pi_mono p (fun _ y => y) m.1 (portion_event a.1 b e) (cylinder_event a.1 b)
    (fun _ w => ((tapeMeet_spec _ _ _).mp w).1)
  rw [cylinder_value p s a m h t b] at u
  have w : M.sub (CutOne M) (RationalCut M r) := by
    rcases d with g|g
    · exact rational_sub (rationalCut_mem r) ((rationalCut_has _ _).mpr g)
    rw [←rationalCut_congr g]
    exact fun _ y => y
  have z := cut_mul_mono_right_slice v (cutOne_mem M) (rationalCut_mem r) w
  rw [cut_mul_one v] at z
  exact fun _ k => z _ (u _ k)

theorem fubini_upper (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) (b : Event (piChart M X Dm I) H)
    (r : QPos M) (w : ∀ x, M.mem x H → M.sub (mass M X I J ζ E x) (RationalCut M r)) :
    M.sub (read M ν (portion M X I H E)) (CutMul M (read M ξ H) (RationalCut M r)) := by
  rcases q_trichotomy (qOne M) r with d|d|d
  · exact upper_scale p s a m h t e b r (.inl d)
  · exact upper_scale p s a m h t e b r (.inr d)
  let q := qSub (qOne M) r d
  have v := h.1.cuts _ b
  have y := rationalCut_mem r
  have z := rationalCut_mem q
  have yb : M.sub (RationalCut M r) (CutOne M) := rational_sub (cutOne_mem M) ((rationalCut_has _ _).mpr d)
  have eq : CutAdd M (RationalCut M q) (RationalCut M r) = CutOne M := by
    rw [cut_add_rational,rationalCut_congr (q_sub_add _ _ d)]
    rfl
  have qb := cut_add_increasing z y
  rw [eq] at qb
  have o := diff_event (whole_event _ _ _) e
  have lower := fubini_lower ad p s a m h t o H b _ z (by
    intro x hx
    have k := b.1 x hx
    have se := section_event p a e k
    have so := diff_event (whole_event _ _ _) se
    have eq' := pi_diff p (tail_sub a) t.1 (whole_event _ _ _) se se.1
    have top : read M ζ (Part M X J) = CutOne M := t.1.one
    rw [top] at eq'
    rw [mass,section_diff,section_top a k]
    apply bounded_cut_cancel _ _ _ z (t.1.cuts _ so) y qb (pi_bound p (tail_sub a) t.1 so) yb
    rw [eq,eq']
    exact cut_add_mono (t.1.cuts _ so) (t.1.cuts _ se) (t.1.cuts _ so) y (fun _ j => j) (w x hx))
  have l := portion_event a.1 b e
  have i := m.1.cuts _ l
  have j := m.1.cuts _ (portion_event a.1 b o)
  have bound := pi_bound p a.1 h.1 b
  have scaled {c} (k : M.mem c (NumberCuts M)) (z' : M.sub c (CutOne M)) :
      M.sub (CutMul M (read M ξ H) c) (CutOne M) := by
    have f := cut_mul_mono_right_slice v k (cutOne_mem M) z'
    rw [cut_mul_one v] at f
    exact fun _ x => bound _ (f _ x)
  apply bounded_cut_cancel _ _ _ i (cutMul_mem v y) (cutMul_mem v z)
    (pi_bound p (fun _ f => f) m.1 l) (scaled y yb) (scaled z qb)
  rw [cutAdd_comm i (cutMul_mem v z),cutAdd_comm (cutMul_mem v y) (cutMul_mem v z),
    ←cut_left_distrib v z y,eq,cut_mul_one v]
  exact fun _ f => (charge_add p s a m h t e b).symm ▸
    cut_add_mono (cutMul_mem v z) i j i lower (fun _ x => x) _ f

end IU8101.FO.Probability
