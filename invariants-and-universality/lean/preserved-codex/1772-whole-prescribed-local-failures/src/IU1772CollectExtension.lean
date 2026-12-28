import IU1772CollectReservoir
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}


def envelope (B : GroundZF M) (P : InternalForcing M) (am : A ∈ M)
    (c : ClosedNames P.carrier A) : Code P := by
  refine ⟨prod A P.carrier,(ground_space P B).prod am P.carrier_mem,?_⟩
  apply (hereditaryName_iff P _).mpr
  intro e k
  obtain ⟨x,xa,p,pc,rfl⟩ := mem_prod.mp k
  exact ⟨x,⟨p,pc⟩,rfl,closed_sound P c xa⟩

theorem envelope_get (B : GroundZF M) (gen : Generic P G) (am : A ∈ M)
    (c : ClosedNames P.carrier A) :
    x ∈ (envelope B P am c).get G ↔ ∃ σ ∈ A, x = val P G σ := by
  constructor
  · intro h
    obtain ⟨σ,p,k,_,l⟩ := (mem_val P G _ _).mp h
    exact ⟨σ,(pair_mem_prod.mp k).1,l⟩
  rintro ⟨σ,k,rfl⟩
  obtain ⟨p,g⟩ := gen.nonempty
  exact (mem_val P G _ _).mpr ⟨σ,p,pair_mem_prod.mpr ⟨k,p.property⟩,g,rfl⟩

theorem lift_params {v : Nat → ZFSet.{u}} (hv : Params (extension P G) v) :
    ∃ w, Names P w ∧ readArgs P G w = v := by
  have m (i) := (mem_extension P G _).mp (hv i)
  choose w hm hn he using m
  exact ⟨w,fun i => ⟨hm i,hn i⟩,funext fun i => (he i).symm⟩

theorem extension_collection (B : GroundZF M) (h : CollectionZF M)
    (gen : Generic P G) : CollectionZF (extension P G) := by
  intro φ v hv a am ex
  obtain ⟨w,k,rfl⟩ := lift_params hv
  obtain ⟨τ,tm,nt,rfl⟩ := (mem_extension P G _).mp am
  obtain ⟨A,m,c,b⟩ := reservoir B h ⟨τ,tm,nt⟩ φ k
  refine ⟨_,(envelope B P m c).mem G,?_⟩
  intro x l
  obtain ⟨σ,sa,d⟩ := b G gen x l (ex _ l)
  exact ⟨_,(envelope_get B gen m c).mpr ⟨σ,sa,rfl⟩,d⟩


end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
