import FirstJump.Internal.Estimates.Realization
import FirstJump.Scalar.Internal.Density

/-! Exact volume for two prefixes of possibly different lengths in the
Scalar provider's interleaved output representation. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
open FirstJump.Scalar.Internal
variable {X Z Y W U B : Real M} {m k ℓ n p q : N M}

def rect (m k : N M) (Y W x : Real M) :=
  Cyl (evenTape x) m = Cyl Y m ∧ Cyl (oddTape x) k = Cyl W k

theorem rectR (m k : N M) (Y W : Real M) : Region M (rect m k Y W) :=
  fun x => (cylinder_region Y m (evenD x)).and (cylinder_region W k (oddD x))

theorem rectL (m k : N M) (Y W : Real M) : Local (ev (plus k m)) (rect m k Y W) :=
  fun _ _ e t => ⟨(cyl_eq ((pair_agreement e).1.mono (leQ _ _))).symm.trans t.1,
    (cyl_eq ((pair_agreement e).2.mono (leP _ _))).symm.trans t.2⟩

theorem cylinderL (m : N M) (Y : Real M) :
    Local m (fun x => Cyl x m = Cyl Y m) :=
  fun _ _ e t => (cyl_eq e).symm.trans t

theorem rect_mass (m k : N M) (Y W : Real M) :
    vol (rect m k Y W) (ev (plus k m)) ≤ Dyad.unit (plus k m) := by
  have e : size (rect m k Y W) (ev (plus k m)) = pow (plus k m) := by
    unfold rect
    rw [independent_counts (P:=fun x => Cyl x m = Cyl Y m) (Q:=fun x => Cyl x k = Cyl W k)
        (cylinder_region Y m) (cylinder_region W k) (plus k m),
      size_scale (cylinder_region W k) (cylinderL k W),comm k m,
      size_scale (cylinder_region Y m) (cylinderL m Y),cylinder_size,cylinder_size]
    rw [pow_add]
    exact times_comm _ _
  have w : (vol (rect m k Y W) (ev (plus k m))).At (ev (plus k m)) (pow (plus k m)) := by
    rw [←e]
    exact Dyad.own _
  exact (w.le ((Dyad.own (Dyad.unit _)).up _)).mpr (refl _)

theorem code_bound {P : Real M → Prop} (r : Region M P) (l : Local n P)
    (v : vol P n ≤ Dyad.unit m) :
    ∃ U, (∀ x, OpenAt U 0 x ↔ P x) ∧ BoundBy U 0 1 (pow m) := by
  obtain ⟨U,t⟩ := solo_open r l.overt
  refine ⟨U,t,(boundBy_iff _ _ _ _).mpr (fun k => ?_)⟩
  have e := size_mono (stageR U 0 k) r (plus k n) (fun x p => (t x).mp (stage_open x p))
  rw [size_scale (stageR _ _ _) (stageL _ _ _),comm k n,size_scale r l] at e
  have b : vol (stage U 0 k) k ≤ vol P n := e
  exact Dyad.le_le b v

theorem price_ae {P : Real M → Prop} (h : BoundBy B 0 (p ⊠ 1) (q ⊠ pow m))
    (l : 0 < q) (e : NullSet (fun r => P r ∧ ¬OpenAt B 0 r)) :
    Ceiling P ⟨p,m⟩ := by
  have y : BoundBy B 0 p (pow m) := by
    intro i
    have t := h i
    rw [oneR] at t
    have w := mul_le (show 1 ≤ q from Sle.mpr l) (refl (pow m))
    rw [unit_times] at w
    exact ll (mul_le (refl _) w) t
  have w := (boundBy_iff B 0 p m).mp y
  refine Ceiling.ae ?_ e
  exact fun k => ⟨B,fun _ h => h,fun i => Dyad.le_le (w i) (Dyad.add_right _ _)⟩

end FirstJump.Internal.Estimates
