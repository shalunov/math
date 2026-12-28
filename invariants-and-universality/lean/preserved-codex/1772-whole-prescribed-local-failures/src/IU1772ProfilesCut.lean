import IU1772ProfilesReflect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def same (U F k i j : ZFSet.{u}) :=
  ∀ x ∈ k, ∀ y ∈ U, pair i (pair x y) ∈ F ↔ pair j (pair x y) ∈ F

def comparisons (M e U F : ZFSet.{u}) :=
  pairSep (fun k p => split M p (same U F k)) e (prod e e)

theorem comparisons_mem (W : Space M) (em : e ∈ M) (um : U ∈ M) (fm : F ∈ M) :
    comparisons M e U F ∈ M := by
  have v := two um fm
  exact relation W em (W.prod em em) v _ (splitTest W Slot.new
    (fun (w : ZFSet.{u} × ZFSet.{u} × _) => same U F w.2.1)
    (Test.every W Slot.new.up.up.up
      (Test.every W (parameter v 0).up.up.up.up.up
      ((markTest W Slot.new.up.up.up Slot.new.up Slot.new (parameter v 1).up.up.up.up.up.up).iff
        (markTest W Slot.new.up.up Slot.new.up Slot.new (parameter v 1).up.up.up.up.up.up)))))

theorem comparisons_iff (W : Space M) (em : e ∈ M) (ke : k ∈ e) (i j : El e) :
    pair k (pair i.val j.val) ∈ comparisons M e U F ↔ same U F k i.val j.val := by
  rw [comparisons,rel_pair,split_iff,and_iff_right ke,
    and_iff_right (pair_mem_prod.mpr ⟨i.property,j.property⟩),
    and_iff_right (W.down em i.property),and_iff_right (W.down em j.property)]

theorem restricted (W : Space M) (em : e ∈ M) (tm : t ∈ M) (xm : X ∈ M)
    {v : El e → ZFSet.{u}} (fm : F ∈ M) (q : Matrix Y F v) (xy : X ⊆ Y)
    (sm : ∀ i, SmallIn M t (v i)) :
    Encoded M (fun i => v i ∩ X) := by
  have r := two xm fm
  let S := Short M t X
  let R := pairSep (fun i z => ∀ x ∈ X, x ∈ z ↔ pair i x ∈ F) e S
  have rm : R ∈ M := relation W em (short_mem W tm xm) r _
    (Test.every W (parameter r 0).up.up ((Test.mem Slot.new Slot.new.up).iff
      (Test.edge W Slot.new.up.up Slot.new (parameter r 1).up.up.up)))
  refine ⟨R,rm,?_⟩
  intro i z
  have h : v i ∩ X ∈ M := by
    have d := payload_mem' W xm fm (W.down em i.property)
    suffices payload X F i.val = v i ∩ X by exact this ▸ d
    apply ZFSet.ext
    intro x
    rw [payload_iff,mem_inter,@and_comm (x ∈ v i) _]
    exact and_congr_right fun g => (q.read i (xy g)).symm
  rw [rel_pair,and_iff_right i.property]
  constructor
  · rintro ⟨p,w⟩
    apply ZFSet.ext
    intro x
    rw [mem_inter,and_comm]
    exact ⟨fun l => ⟨(short_iff.mp p).1 l,(q.read i (xy ((short_iff.mp p).1 l))).mpr
      ((w _ ((short_iff.mp p).1 l)).mp l)⟩,fun ⟨l,m⟩ => (w _ l).mpr ((q.read i (xy l)).mp m)⟩
  rintro rfl
  refine ⟨short_iff.mpr ⟨fun _ l => (mem_inter.mp l).2,h,
    small_sub W tm (sm i) h (fun _ l => (mem_inter.mp l).1)⟩,?_⟩
  intro x hx
  exact mem_inter.trans ((and_iff_left hx).trans (q.read i (xy hx)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
