import IU1772BranchesRoster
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
theorem row_iff (sm : σ ∈ M) (im : i ∈ M) {p : P.Conditions} :
    Row W P.carrier P.orderCode v φ i p.val σ ↔
      HereditaryName P σ ∧ Force P p (push σ (push (checkName P i) v)) φ := by
  rw [Row,certified P B sm,check_eq W B P im]

include B in
theorem indexed_exists (col : CollectionZF M) (tm : t ∈ M)
    (hv : Names P v) (φ : Sentence) :
    ∃ F ∈ M, IndexedName W P.carrier P.orderCode v φ t F := by
  obtain ⟨R,m,r⟩ := check_rows (P := P) B tm
  have u := B.basic.checkFragment P
  let X := sUnion (sUnion R)
  have xm : X ∈ M := u.sUnion (u.sUnion m)
  have xi (i) (k : i ∈ t) : checkName P i ∈ X := by
    have j := (r i k _).mpr rfl
    have a : ({i,checkName P i} : ZFSet.{u}) ∈ pair i (checkName P i) :=
      mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))
    exact mem_sUnion.mpr ⟨_,mem_sUnion.mpr ⟨_,j,a⟩,
      mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))⟩
  obtain ⟨Y,ym,d⟩ := collect_forcing B col φ hv xm
  let F := pairSep (fun σ p => ∃ i ∈ t, Row W P.carrier P.orderCode v φ i p σ) Y P.carrier
  have m₁ : Params M v := fun i => (hv i).1
  have m₂ := ((m₁.cons P.order_mem).cons P.carrier_mem).cons tm
  have a : Bundle W (root M (push t (push P.carrier (push P.orderCode v)))) (fun _ => v) :=
    fun i => .direct (parameter m₂ (i+3))
  have fm : F ∈ M := relation W ym P.carrier_mem m₂ _
    (Test.someIn W (parameter m₂ 0).up.up
      (rowTest B φ (parameter m₂ 1).up.up.up (parameter m₂ 2).up.up.up
        a.up.up.up Slot.new Slot.new.up Slot.new.up.up))
  refine ⟨F,fm,?_,?_⟩
  · intro z k
    obtain ⟨s,h,p,l,rfl,b⟩ := mem_pairSep.mp k
    exact ⟨_,W.down ym h,_,W.down P.carrier_mem l,rfl,l,b⟩
  rintro i k p l ⟨s,sm,y⟩
  have im := W.down tm k
  let q : P.Conditions := ⟨p,l⟩
  obtain ⟨σ,m,h⟩ := d _ (xi i k) q ⟨s,sm,(row_iff W B sm im (p := q)).mp y⟩
  have e := (row_iff W B (W.down ym m) im (p := q)).mpr h
  exact ⟨_,W.down ym m,rel_pair.mpr ⟨m,l,i,k,e⟩,e⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end
