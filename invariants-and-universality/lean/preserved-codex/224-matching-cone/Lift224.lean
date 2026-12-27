import Path224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}

theorem rest_read (x : M.obj) {i : M.obj} (h : M.mem i F) :
    read M (IU224.restrict M F x) i = read M x i :=
  IU224.lookup ((V.const x).rd (V.root _)) h

theorem rest_rest (h : M.sub F L) (y : M.obj) :
    IU224.restrict M F (IU224.restrict M L y) = IU224.restrict M F y :=
  array_eq (f:=read M (IU224.restrict M L y)) (p:=read M y)
    (array_spec (by fo)) (array_spec (by fo)) (fun i hi => rest_read _ (h _ hi))

theorem lift_one (sub : M.sub L J)
    (c : ∀ y, DegreesAt M L y → Passes M L K b y → M.mem y E)
    (dy : IU224.Maps M J (IU224.degrees M) y) (g : Passes M L K b y) :
    M.mem (IU224.restrict M L y) E := by
  apply c _ (degMap.mpr (IU224.rest_maps sub dy))
  intro F h i hi
  rw [rest_rest h.1]; exact g F h i hi

theorem all_representatives (ad : AD M) (z : ZeroOne M) (cj : CountableIn M J)
    (act : IU224.Action M J H) (hb : IU222FO.Rows M J b) (p : IU224.Preserves M J H b)
    (sub : M.sub L J) (full : Typical M L (fun r => M.mem (draw M L b r) E)) :
    Typical M J (fun r => ∀ y, M.mem y (IU224.sample M J H b r) →
      M.mem (IU224.restrict M L y) E) := by
  obtain ⟨K,c⟩ := compact_tests ad (countable_sub cj sub) full
  exact (tests (fair ad z) cj act hb p sub K).imp fun _ _ t y hy =>
    lift_one sub c ((IU224.orbit_mem _ _ _ _).mp hy).1 (fun F h i u => t F h i u y hy)

theorem outer_lift (ad : AD M) (z : ZeroOne M)
    (ci : CountableIn M I) (cj : CountableIn M J) (li : IU224.Layout M I e)
    (lj : IU224.Layout M J d) (act : IU224.Action M J H)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b) (p : IU224.Preserves M J H b)
    (u : IU224.UF M T U) (hf : M.mem f (IU224.Witness M I G J H T))
    (ex : IU224.Exact M I G a e J H b d T U f)
    (sub : M.sub L J) (full : Typical M L (fun r => M.mem (draw M L b r) E)) :
    ∃ C, M.mem C U ∧ M.sub C T ∧ ∀ t, M.mem t C →
      Typical M I (fun r => ∀ y, M.mem y (IU224.out M I G a f t r) →
        M.mem (IU224.restrict M L y) E) := by
  obtain ⟨K,c⟩ := compact_tests ad (countable_sub cj sub) full
  obtain ⟨C,hC,s,g⟩ := extract (fair ad z) cj hb act p u
    ((transport_iff ad z ci cj li lj).mpr ex) sub K
  refine ⟨C,hC,s,fun t ht => (g t ht).imp fun r hr h y hy => ?_⟩
  have a₀ : M.mem (IU224.out M I G a f t r) (IU224.orbits M J H) :=
    ((IU224.maps_iff _ _ _).mp hf).1 _ ((IU224.cross_mem _ _ _ _).mpr
      ⟨s t ht,(IU224.orbits_mem _ _ _).mpr ⟨_,IU224.draw_maps _ _ (raw.mp ha) (raw.mp hr),rfl⟩⟩)
  exact lift_one sub c ((IU224.rep_iff act a₀ y).mp hy).1 (fun F l i w => h F l i w y hy)

end Joined224
