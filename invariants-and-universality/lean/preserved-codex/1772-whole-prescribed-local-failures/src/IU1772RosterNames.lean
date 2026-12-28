import IU1772RosterArray
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M}

theorem nice_name (B : GroundZF M) (h : Hyp M D L) (ix : Indexed M P.carrier)
    (em : e ∈ M) (ne : Next M t e) (cc : ChainCondition P e) (A : Code P) :
    ∃ K ∈ books M P.carrier t, ∀ G : Set P.Conditions, Generic P G →
      ∀ x ∈ prod t t, x ∈ A.get G ↔ ∃ p ∈ G, pair x p.val ∈ K := by
  have W := ground_space P B
  have tm := W.down em ne.1
  have xm := W.prod tm tm
  obtain ⟨F,fm,_,read⟩ := membership_table P B xm A.inside
  obtain ⟨K,km,s,b,w⟩ := compress W h ix em ne cc xm fm
  refine ⟨K,books_iff.mpr ⟨s,km,b⟩,?_⟩
  intro G g x l
  have sm := checkName_mem P (B.basic.checkFragment P) (W.down xm l)
  have k := ground_atomic_mem P B.basic g sm A.inside
  rw [val_checkName P G g.nonempty] at k
  rw [w G g _ l]
  exact k.trans (exists_congr fun p => and_congr_right fun _ => (read x l p).symm)

theorem recover (B : GroundZF M) (h : Hyp M D L) (ix : Indexed M P.carrier)
    (em : e ∈ M) (ne : Next M t e) (cc : ChainCondition P e)
    {G : Set P.Conditions} (g : Generic P G) (xm : X ∈ extension P G) (s : Simple t X) :
    ∃ K ∈ books M P.carrier t, Decodes P t K G X := by
  obtain ⟨σ,sm,w,rfl⟩ := (mem_extension P G _).mp xm
  obtain ⟨K,k,m⟩ := nice_name B h ix em ne cc ⟨σ,sm,w⟩
  exact ⟨K,k,s,fun _ a _ b _ => m _ g _ (pair_mem_prod.mpr ⟨a,b⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
end
