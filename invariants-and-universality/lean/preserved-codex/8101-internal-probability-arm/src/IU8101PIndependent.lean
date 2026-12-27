import IU8101PExtension
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ G H U V : M.obj}

theorem cross_spec (X I J U V z : M.obj) :
    M.mem z (cross M X I J U V) ↔ M.mem z (Part M X M.omega) ∧
      M.mem (rest M I z) U ∧ M.mem (rest M J z) V := by
  rw [cross_back,back_spec (rest_internal _ _),cylinder,back_spec (rest_internal _ _),and_assoc]

theorem cross_glued (a : Split M I J) (X G H : M.obj) (n k : N M) :
    cross M X I J (rect M X I G n) (rect M X J H k) =
    rect M X M.omega (glued M X I G H n k) (plus n k) := by
  have l : rect M X I (glued M X I G H n k) (plus n k) = rect M X I G n :=
    pad_rect (leP _ _) fun i t => by rw [(glued_spec _ _ _ _ _ _).2,ite_eq_left t]
  have r : rect M X J (glued M X I G H n k) (plus n k) = rect M X J H k :=
    pad_rect (leQ _ _) fun i t => by rw [(glued_spec _ _ _ _ _ _).2,ite_eq_right ((a.2 _).mp t).2]
  apply M.ext
  intro z
  rw [cross_spec]
  by_cases h : M.mem z (Part M X M.omega)
  · rw [and_iff_right h,rest_rect a h,l,r]
  exact iff_of_false (fun t => h t.1) (fun t => h ((rect_spec _ _ _ _ _).mp t).1)

theorem independent_rect (s : Supplied M X Dm μ) (a : Split M I J)
    (m : ProductLaw M X Dm μ M.omega ν) (h : ProductLaw M X Dm μ I ξ)
    (t : ProductLaw M X Dm μ J ζ) (g : Factors M X Dm I G) (b : Factors M X Dm J H)
    (n k : N M) :
    read M ν (cross M X I J (rect M X I G n) (rect M X J H k)) =
    CutMul M (read M ξ (rect M X I G n)) (read M ζ (rect M X J H k)) := by
  rw [cross_glued a,rectangle_split s a m h t (glued_factors g b n k)]
  have l : rect M X I (glued M X I G H n k) (plus n k) = rect M X I G n :=
    pad_rect (leP _ _) fun i y => by rw [(glued_spec _ _ _ _ _ _).2,ite_eq_left y]
  have r : rect M X J (glued M X I G H n k) (plus n k) = rect M X J H k :=
    pad_rect (leQ _ _) fun i y => by rw [(glued_spec _ _ _ _ _ _).2,ite_eq_right ((a.2 _).mp y).2]
  rw [l,r]

theorem independent (p : Codes M X Dm C R) (s : Supplied M X Dm μ) (a : Split M I J)
    (m : ProductLaw M X Dm μ M.omega ν) (h : ProductLaw M X Dm μ I ξ)
    (t : ProductLaw M X Dm μ J ζ) (e : Event (piChart M X Dm I) U) (f : Event (piChart M X Dm J) V) :
    read M ν (cross M X I J U V) = CutMul M (read M ξ U) (read M ζ V) := by
  have r := tail_sub a
  have l (E F : M.obj) : cross M X I J E F = back M (cylinder M X J F) (rest M I) E :=
    (meet_sym _ _).trans (cross_back X J I F E)
  rw [l,cutMul_comm (h.1.cuts _ e) (t.1.cuts _ f)]
  refine scaled_pi p a.1 m.1 h.1 (t.1.cuts _ f) (pi_bound p r t.1 f) (rest_internal _ I)
    (fun E b => by rw [←l];exact cross_event a.1 r b f) ?_ e
  intro G g n
  have b := rect_borel p g n
  rw [←l,cross_back,cutMul_comm (t.1.cuts _ f) (h.1.cuts _ b)]
  refine scaled_pi p r m.1 t.1 (h.1.cuts _ b) (pi_bound p a.1 h.1 b) (rest_internal _ J)
    (fun E y => by rw [←cross_back];exact cross_event a.1 r b y) ?_ f
  intro H y k
  rw [←cross_back]
  exact independent_rect s a m h t g y n k

theorem cross_section (a : Split M I J) {x : M.obj} (hx : M.mem x (Part M X I))
    (U : M.obj) (v : M.sub V (Part M X J)) :
    sectionAt M X I J (cross M X I J U V) x = if M.mem x U then V else M.empty := by
  apply M.ext
  intro y
  rw [section_spec,cross_spec]
  by_cases hy : M.mem y (Part M X J)
  · obtain ⟨b,r,k⟩ := join_product a hx hy
    rw [r,k,and_iff_right hy,and_iff_right b]
    by_cases h : M.mem x U
    · rw [ite_eq_left h,and_iff_right h]
    rw [ite_eq_right h]
    exact iff_of_false (fun w => h w.1) (M.empty_spec _)
  exact iff_of_false (fun w => hy w.1) (by split;exact fun t => hy (v _ t);exact M.empty_spec _)

end IU8101.FO.Probability
