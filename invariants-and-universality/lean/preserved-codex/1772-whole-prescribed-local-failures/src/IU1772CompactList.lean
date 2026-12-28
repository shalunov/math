import IU1772CompactClosed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space N) (Q : InternalForcing N) (zm : Z ∈ N)
local notation "C₁" => InternalForcing.carrier Q
local notation "O₁" => InternalForcing.orderCode Q
local notation "L₀" => lowOrder W Q zm
def Targets (C A R Z t j x f B I T : ZFSet.{u}) :=
  pairSep (fun i p => ∀ y ∈ Z, ∀ w ∈ t, pair j (image y w) ∈ f →
    pair (pair j (image y w)) i ∈ B → Verdict C A R x y p) I T

include W in
theorem targets_code (cm : C ∈ N) (am : A ∈ N) (rm : R ∈ N) (zm : Z ∈ N) (tm : t ∈ N)
    (jm : j ∈ N) (xm : x ∈ N) (fm : f ∈ N) (bm : b ∈ N) (im : I ∈ N) (sm : T ∈ N) :
    Targets C A R Z t j x f b I T ∈ N := by
  have tr : Transitive N := fun _ h _ v => W.down h v
  have v := (((((((two fm bm).cons xm).cons jm).cons tm).cons zm).cons rm).cons am).cons cm
  exact relation W im sm v _
    (Test.every W (parameter v 3).up.up (Test.every W (parameter v 4).up.up.up
      ((markTest W (parameter v 5).up.up.up.up Slot.new.up Slot.new (parameter v 7).up.up.up.up).imp
        ((slotTest W (parameter v 5).up.up.up.up Slot.new.up Slot.new Slot.new.up.up.up
          (parameter v 8).up.up.up.up).imp
          (verdictTest tr (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
            (parameter v 2).up.up.up.up (parameter v 6).up.up.up.up Slot.new.up Slot.new.up.up)))))

theorem targets_dense (T : InternalForcing N)
    (inj : Injects f I b)
    (dec : ∀ y ∈ Z, ∀ p : T.Conditions, ∃ q, T.le q p ∧ Verdict C A R x y q.val) :
    DenseList T I (Targets C A R Z t j x f b I T.carrier) := by
  intro i l p
  by_cases some : ∃ y ∈ Z, ∃ w ∈ t, pair (pair j (image y w)) i ∈ b
  · obtain ⟨y,yz,w,_,h⟩ := some
    obtain ⟨q,k,u⟩ := dec y yz p
    refine ⟨q,k,rel_pair.mpr ⟨l,q.property,?_⟩⟩
    intro a _ z _ _ e
    rw [(pair_inj.mp (pair_inj.mp (inj.2 _ _ _ e h)).2).1]
    exact u
  exact ⟨p,T.refl p,rel_pair.mpr ⟨l,p.property,fun y k w r _ u => (some ⟨y,k,w,r,u⟩).elim⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
