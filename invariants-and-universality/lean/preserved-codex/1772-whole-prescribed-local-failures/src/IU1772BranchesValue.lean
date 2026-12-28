import IU1772BranchesCollect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
variable {v : Nat → ZFSet.{u}} {φ : Sentence} (W : Space M) (B : GroundZF M)
include B in
theorem indexed_code (d : IndexedName W P.carrier P.orderCode v φ t F) :
    HereditaryName P F := by
  apply (hereditaryName_iff P _).mpr
  intro z k
  obtain ⟨σ,sm,p,_,l,b,_,_,c,_⟩ := d.1 z k
  exact ⟨σ,⟨p,b⟩,l,(certified P B sm).mp c⟩

def indexed (W : Space M) (B : GroundZF M) (fm : F ∈ M)
    (d : IndexedName W P.carrier P.orderCode v φ t F) : Code P :=
  ⟨F,fm,indexed_code W B d⟩

theorem value (tm : t ∈ M) (hv : Names P v) (fm : F ∈ M)
    (d : IndexedName W P.carrier P.orderCode v φ t F) (g : Generic P G)
    (am : A ∈ extension P G) (fn : IsFunc t U A)
    (read : ∀ i ∈ t, ∀ z ∈ extension P G,
      Holds (extension P G) (push z (push i (readArgs P G v))) φ ↔
        ∃ y ∈ U, z = pair i y ∧ z ∈ A) :
    (indexed W B fm d).get G = A := by
  have b := B.basic.checkFragment P
  have l (i) (k : i ∈ t) (σ) (m : σ ∈ M) (h : HereditaryName P σ) :
      (∃ p ∈ G, Force P p (push σ (push (checkName P i) v)) φ) ↔
        ∃ y ∈ U, val P G σ = pair i y ∧ val P G σ ∈ A := by
    rw [← force_pair B g φ hv m h (checkName_mem P b (W.down tm k)) (hereditary_checkName P i),
      val_checkName P G g.nonempty]
    exact read _ k _ ((mem_extension P G _).mpr ⟨_,m,h,rfl⟩)
  ext z
  change z ∈ val P G F ↔ _
  rw [mem_val]
  constructor
  · rintro ⟨σ,p,x,y,rfl⟩
    obtain ⟨sm,_,_,i,k,r⟩ := split_iff.mp (d.1 _ x)
    obtain ⟨h,f⟩ := (row_iff W B sm (W.down tm k) (p := p)).mp r
    obtain ⟨_,_,_,a⟩ := (l _ k _ sm h).mp ⟨p,y,f⟩
    exact a
  intro h
  obtain ⟨i,k,y,r,e⟩ := mem_prod.mp (fn.1 h)
  have im := W.down tm k
  have zN := (generic_space B g).down am h
  obtain ⟨σ,m,a,rfl⟩ := (mem_extension P G _).mp zN
  obtain ⟨p,x,q⟩ := (l _ k _ m a).mpr ⟨_,r,e,h⟩
  obtain ⟨τ,s,j,o⟩ := d.2 _ k _ p.property ⟨σ,m,(row_iff W B m im (p := p)).mpr ⟨a,q⟩⟩
  obtain ⟨n₁,t₁⟩ := (row_iff W B s im (p := p)).mp o
  obtain ⟨y',_,e',h'⟩ := (l _ k _ s n₁).mp ⟨p,x,t₁⟩
  refine ⟨_,p,j,x,?_⟩
  rw [e,e']
  exact congrArg (pair i) ((fn.2 i k).unique (e ▸ h) (e' ▸ h'))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end
