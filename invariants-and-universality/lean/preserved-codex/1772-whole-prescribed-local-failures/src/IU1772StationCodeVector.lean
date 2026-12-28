import IU1772StationCodeRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
def vector (W : Space M) (A O C n t X j χ V J s H R : ZFSet.{u}) :=
  push (check W A O) (push (check W A C) (push (check W A n) (push (check W A t) (push (check W A X) (push (check W A j) (push (check W A χ) (push (check W A V) (push (genName W A) (push (check W A J) (push (check W A s) (push (check W A H) (push (check W A R) (fun i => check W A (num i))))))))))))))

theorem read_more (G : Set P.Conditions) (x : ZFSet.{u}) (v : Nat → ZFSet.{u}) :
    readArgs P G (push x v) = push (val P G x) (readArgs P G v) := by
  funext i
  cases i <;> rfl

theorem vector_names (W : Space M) (B : GroundZF M) (P : InternalForcing M)
    (o : Digits O) (Om : O ∈ M) (Cm : C ∈ M) (nm : n ∈ M) (tm : t ∈ M) (Xm : X ∈ M) (jm : j ∈ M) (χm : χ ∈ M) (Vm : V ∈ M) (Jm : J ∈ M) (sm : s ∈ M) (Hm : H ∈ M) (Rm : R ∈ M) :
    Names P (vector W P.carrier O C n t X j χ V J s H R) := by
  have step {x} (m : x ∈ M) : HereditaryName P (check W P.carrier x) := by
    rw [check_eq W B P m]
    exact hereditary_checkName P _
  have d : HereditaryName P (genName W P.carrier) := by
    rw [gen_eq W B P]
    exact hereditary_genericName P
  have z : Names P (fun i => check W P.carrier (num i)) := fun i =>
    ⟨check_mem W B P.carrier_mem (W.down Om (o.mem i)),step (W.down Om (o.mem i))⟩
  exact (((((((((((((z).more (check_mem W B P.carrier_mem Rm) (step Rm)).more (check_mem W B P.carrier_mem Hm) (step Hm)).more (check_mem W B P.carrier_mem sm) (step sm)).more (check_mem W B P.carrier_mem Jm) (step Jm)).more (gen_mem W B P.carrier_mem) d).more (check_mem W B P.carrier_mem Vm) (step Vm)).more (check_mem W B P.carrier_mem χm) (step χm)).more (check_mem W B P.carrier_mem jm) (step jm)).more (check_mem W B P.carrier_mem Xm) (step Xm)).more (check_mem W B P.carrier_mem tm) (step tm)).more (check_mem W B P.carrier_mem nm) (step nm)).more (check_mem W B P.carrier_mem Cm) (step Cm)).more (check_mem W B P.carrier_mem Om) (step Om)

theorem vector_read (W : Space M) (B : GroundZF M) (g : Generic P G)
    (o : Digits O) (Om : O ∈ M) (Cm : C ∈ M) (nm : n ∈ M) (tm : t ∈ M) (Xm : X ∈ M) (jm : j ∈ M) (χm : χ ∈ M) (Vm : V ∈ M) (Jm : J ∈ M) (sm : s ∈ M) (Hm : H ∈ M) (Rm : R ∈ M) :
    readArgs P G (vector W P.carrier O C n t X j χ V J s H R) =
      args O C n t X j χ V (filterSet P G) J s H R := by
  have q {x} (m : x ∈ M) : val P G (check W P.carrier x) = x := by
    rw [check_eq W B P m,val_checkName P G g.nonempty]
  have d : val P G (genName W P.carrier) = filterSet P G := by
    rw [gen_eq W B P,val_genericName P G g.nonempty]
  have z : readArgs P G (fun i => check W P.carrier (num i)) = num :=
    funext fun i => q (W.down Om (o.mem i))
  simp only [vector,read_more,d,z,q Om,q Cm,q nm,q tm,q Xm,q jm,q χm,q Vm,q Jm,q sm,q Hm,q Rm,args]
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
