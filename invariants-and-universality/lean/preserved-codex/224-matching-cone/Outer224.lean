import Refine224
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

open IU224 (Action Preserves orbits orbit Layout passes dist UF)
theorem layout_event (ad : AD M) (z : ZeroOne M) (c : CountableIn M I)
    (l : Layout M I e) {P : M.obj → Prop} (p : D (base M) P) :
    Typical M I P ↔ IU863.AE (fun x : Real M => P (IU224.rows M I e x.v)) := by
  rw [layoutLaw (fair ad z) c l M.empty p]
  apply singleTape (P:=fun x => P (IU224.rows M I e x.v)) ad
  obtain ⟨W,w⟩ := event_set I p
  intro Γ A x h
  apply D.congr ((IU224.rowsV I e h.v).mem (V.const W))
  exact fun t => (w _).trans (and_iff_right (raw.mpr (IU224.rows_maps _ _ _)))

def Outer (M : Model.{u}) (I G a T U f : M.obj) (P : M.obj → Prop) :=
  ∃ C, M.mem C U ∧ M.sub C T ∧ ∀ t, M.mem t C →
    Typical M I (fun r => P (IU224.out M I G a f t r))

theorem outer_read (ad : AD M) (z : ZeroOne M) (ci : CountableIn M I)
    (li : Layout M I e) (u : UF M T U) {P : M.obj → Prop}
    (p : ∀ {Γ : Type u} {A : Ctx M Γ} {o : Γ → M.obj}, V A o → D A (fun x => P (o x))) :
    Outer M I G a T U f P ↔ ∃ C, M.mem C U ∧ ∀ t, M.mem t C ↔ M.mem t T ∧
      IU863.AE (fun x : Real M => P (IU224.out M I G a f t (IU224.rows M I e x.v))) := by
  let R := fun t r => P (IU224.out M I G a f t r)
  have v {Γ : Type u} {A : Ctx M Γ} {t r : Γ → M.obj} (dt : V A t) (dr : V A r) :
      D A (fun x => R (t x) (r x)) :=
    p ((V.const f).rd (dt.ord (IU224.orbitV I G (IU224.drawV I a dr))))
  have w (t) := layout_event ad z ci li (P:=R t) (v (V.const _) (V.root _))
  constructor
  · rintro ⟨C,h,_,g⟩
    obtain ⟨B,b⟩ := sep T (p:=fun t => Typical M I (R t))
      (d_typical (V.const I) (v (V.root _).up (V.last _)))
    exact ⟨B,u.up _ _ h (fun t ht => (b _).mpr ⟨u.sub _ h t ht,g _ ht⟩)
      (fun _ a => ((b _).mp a).1),fun t => (b t).trans (and_congr_right fun _ => w t)⟩
  rintro ⟨C,h,g⟩
  exact ⟨C,h,u.sub _ h,fun t ht => (w t).mpr ((g t).mp ht).2⟩

theorem outer_exact (ad : AD M) (z : ZeroOne M) (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U) (ha : IU222FO.Rows M I a) :
    IU224.Exact M I G a e J H b d T U f ↔ ∀ E, M.sub E (orbits M J H) →
      (Typical M J (fun r => M.mem (IU224.sample M J H b r) E) ↔
        Outer M I G a T U f (fun o => M.mem o E)) := by
  rw [IU224.all_events (raw.mp ha) _ _ _ _ _ _ _ u]
  exact forall_congr' fun E => imp_congr_right fun hE =>
    iff_congr (dist_read ad z cj lj hE b)
      (outer_read ad z ci li u (P:=fun o => M.mem o E) (fun v => v.mem (V.const _))).symm

theorem out_valid (ha : IU222FO.Rows M I a) (hf : M.mem f (IU224.Witness M I G J H T))
    {t : M.obj} (ht : M.mem t T) (hr : IU222FO.Rows M I r) :
    M.mem (IU224.out M I G a f t r) (orbits M J H) :=
  ((IU224.maps_iff _ _ _).mp hf).1 _ ((IU224.cross_mem _ _ _ _).mpr
      ⟨ht,sample_valid ha hr G⟩)

end Joined224
