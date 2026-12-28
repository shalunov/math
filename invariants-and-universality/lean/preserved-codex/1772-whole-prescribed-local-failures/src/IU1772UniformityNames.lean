import IU1772UniformitySelection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def pushName (a : Code P) (v : Nat → ZFSet.{u}) := push a.raw v

theorem pushes {v} (a : Code P) (h : Names P v) : Names P (pushName a v) :=
  h.more a.inside a.hereditary

theorem args_push {v} (a : Code P) :
    readArgs P G (pushName a v) = push (a.get G) (readArgs P G v) := by
  funext i
  cases i <;> rfl

def numbers (_B : GroundZF M) (P : InternalForcing M) := fun i => checkName P (num i)

theorem numbers_names (B : GroundZF M) (P : InternalForcing M) (om : O ∈ M) (o : Digits O) :
    Names P (numbers B P) :=
  fun i => ⟨checkName_mem P (B.basic.checkFragment P) (P.down om (o.mem i)),hereditary_checkName P _⟩

theorem numbers_read (B : GroundZF M) (gen : Generic P G) :
    readArgs P G (numbers B P) = num :=
  funext fun _ => val_checkName P G gen.nonempty _

theorem filter_name (B : GroundZF M) (P : InternalForcing M) :
    ∃ D : Code P, ∀ G : Set P.Conditions, Generic P G →
      ∀ x, x ∈ D.get G ↔ ∃ p ∈ G, x = p.val := by
  have W := ground_space P B
  have m := P.carrier_mem
  have r : pairSep (fun a b => a = b) P.carrier P.carrier ∈ M :=
    relation W m m (two m m) _ (Test.eq Slot.new.up Slot.new)
  obtain ⟨Z,h⟩ := reify P B m r rel_sub
  refine ⟨Z,fun _ g x => (h g x).trans ?_⟩
  exact ⟨fun ⟨p,k,l⟩ => ⟨p,k,(rel_pair.mp l).2.2⟩,
    fun ⟨p,k,l⟩ => ⟨p,k,rel_pair.mpr ⟨l.symm ▸ p.property,p.property,l⟩⟩⟩

theorem named_selection (B : GroundZF M) (om : O ∈ M) (o : Digits O)
    (U : Code P) {v} (names : Names P v) :
    ∃ A : Code P, ∀ G : Set P.Conditions, Generic P G → ∀ x,
      x ∈ A.get G ↔ x ∈ U.get G ∧ Holds (extension P G)
        (push x (readArgs P G v)) (bestCode (ground_space P B) om o) := by
  obtain ⟨a,m,_,n,e⟩ := separate_name B (pool P B U.inside).choose_spec U.hereditary
    names (bestCode (ground_space P B) om o)
  exact ⟨⟨a,m,n⟩,fun _ g => e g⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
