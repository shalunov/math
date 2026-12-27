import IU8101PFailure
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν I K W x U : M.obj}

def good (M : Model.{u}) (X I ν W : M.obj) :=
  Chart.part M (Part M X I) fun r => PositiveCut M (read M ν (frozen M X I W r))

theorem good_spec (X I ν W x : M.obj) :
    M.mem x (good M X I ν W) ↔ M.mem x (Part M X I) ∧ PositiveCut M (read M ν (frozen M X I W x)) :=
  Chart.part_spec (D.ex ((V.last _).mem ((V.const _).rd (frozenV _ _ _ (V.root M).up)))) _

theorem vGood (X ν : M.obj) {I W : Γ → M.obj} (a : V A I) (v : V A W) :
    V A (fun t => good M X (I t) ν (W t)) := by
  apply vPart (partV X a)
  apply D.ex
  apply V.mem (V.last _)
  apply V.rd (V.const _)
  apply vPart (V.const _)
  apply V.mem _ v.up.up.up.up.up
  unfold patch
  apply vTab (V.const _)
  have i := V.last A.up.up.up.up.up.up.up
  exact V.ite (i.mem a.up.up.up.up.up.up.up.up) ((V.last A.up).up.up.up.up.up.up.rd i)
    ((V.last A.up.up.up.up).up.up.up.rd i)

theorem vCylinder (X : M.obj) {I E : Γ → M.obj} (a : V A I) (u : V A E) :
    V A (fun t => cylinder M X (I t) (E t)) :=
  vPart (V.const _) ((restV a.up.up (V.last _)).mem u.up.up)

theorem good_event (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (a : M.sub I M.omega)
    (w : Event (piChart M X Dm M.omega) W) :
    Event (piChart M X Dm I) (good M X I ν W) ∧
    (PositiveCut M (read M ν W) ↔ PositiveCut M (read M ν (cylinder M X I (good M X I ν W)))) := by
  have b := opposite a
  have h := product_law ad p s a
  have t := product_law ad p s (tail_sub b)
  have z := (section_law_graph p b t.1 w).2
  have eq : good M X I ν W =
      positiveHeads M X I (ClopenDiff M M.omega I) (arrayLaw M X Dm C μ (ClopenDiff M M.omega I)) W := by
    apply M.ext
    intro y
    rw [z.2,good_spec]
    exact and_congr_right fun u => by rw [frozen_value p s b m h t w u]
  rw [eq,cylinder_value p s b m h t z.1]
  exact ⟨z.1,fubini_positive ad p s b m h t w⟩

theorem nested_good (a : M.sub I K) (b : M.sub K M.omega)
    (hx : M.mem x (Part M X I)) {z : M.obj} (hz : M.mem z (Part M X M.omega))
    (ν W : M.obj) (h : M.mem (rest M K z) (good M X K ν (frozen M X I W x))) :
    M.mem (rest M K (patch M I z x)) (good M X K ν W) := by
  have y := rest_mem b hz
  have q : rest M K (patch M I (rest M K z) x) = rest M K (patch M I z x) := by
    apply On.ext (rest_spec _ _ _).1 (rest_spec _ _ _).1
    intro i hi
    rw [(rest_spec _ _ _).2 i hi,(rest_spec _ _ _).2 i hi,(patch_spec _ _ _ _).2 _ (b _ hi),
      (patch_spec _ _ _ _).2 _ (b _ hi),(rest_spec _ _ _).2 i hi]
  have eq : frozen M X K (frozen M X I W x) (rest M K z) =
      frozen M X K W (rest M K (patch M I z x)) := by
    rw [frozen_nested a,q]
    apply M.ext
    intro r
    rw [frozen_spec]
    apply Iff.trans (Chart.part_spec
      (((patchV K (V.const (rest M K z)) (V.root M)).mem (V.const _)).and
      ((patchV K (V.const _) (V.root M)).mem (V.const _))) r)
    exact and_congr_right fun k => and_iff_right (patch_any b k y).1
  exact (good_spec _ _ _ _ _).mpr ⟨(patch_window a b hx hz).1,
    by rw [←eq];exact ((good_spec _ _ _ _ _).mp h).2⟩

theorem good_meet (p : Codes M X Dm C R) (m : ChartLaw (piChart M X Dm M.omega) ν)
    (b : M.sub K M.omega) (w : Event (piChart M X Dm M.omega) W)
    (u : Event (piChart M X Dm K) U) :
    M.sub (good M X K ν (TapeMeet M (cylinder M X K U) W)) (TapeMeet M U (good M X K ν W)) := by
  intro r h
  obtain ⟨hr,d⟩ := (good_spec _ _ _ _ _).mp h
  apply (tapeMeet_spec _ _ _).mpr
  have e := frozen_event p b (event_meet (cylinder_event b u) w) hr
  have v : M.sub (frozen M X K (TapeMeet M (cylinder M X K U) W) r) (frozen M X K W r) := by
    intro z
    rw [frozen_spec,frozen_spec,tapeMeet_spec]
    exact fun l => ⟨l.1,l.2.2⟩
  refine ⟨?_,(good_spec _ _ _ _ _).mpr ⟨hr,?_⟩⟩
  · by_contra q
    have eq : frozen M X K (TapeMeet M (cylinder M X K U) W) r = M.empty := by
      apply M.ext
      intro y
      rw [frozen_spec,tapeMeet_spec,cylinder,back_spec (rest_internal _ _)]
      exact iff_of_false (fun l => q ((patch_any b l.1 hr).2 ▸ l.2.1.2)) (M.empty_spec _)
    rw [eq,m.empty] at d
    exact (positive_iff _).mp d rfl
  obtain ⟨q,hq⟩ := d
  exact ⟨q,pi_mono p (fun _ z => z) m e (frozen_event p b w hr) v _ hq⟩

end IU8101.FO.Probability
