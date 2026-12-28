import IU1772CaptureSupport
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ)
local notation "Q₃" => Prefix.stage d d.em

theorem locate (h : Hyp M D L) (c : Capacity M n t e)
    (m : Fits M e (raw M P.carrier n t e)) (k : K ∈ books M (Q₃).carrier t) :
    ∃ j, ∃ je : j ∈ e, pair j K ∈ B₀ ∧
      K ⊆ prod (prod t t) (Prefix.stage d (d.space.down d.em je)).carrier := by
  have u := larger_book (bounded d (im := d.em)) k
  obtain ⟨s,se,b⟩ := bounded_entries d.space h c P.carrier_mem m u
  obtain ⟨j,je,sj,z⟩ := d.schedule.2 _ u _ se
  refine ⟨j,je,z,?_⟩
  intro x w
  obtain ⟨y,ym,p,pm,rfl⟩ := mem_prod.mp ((books_iff.mp k).1 w)
  obtain ⟨a,_,f,_,rfl⟩ := mem_prod.mp (bounded d (im := d.em) pm)
  obtain ⟨v,r,_,l⟩ := (stage_iff d d.em (fun _ m => m)).mp pm
  refine pair_mem_prod.mpr ⟨ym,(stage_iff d (d.space.down d.em je) (fun _ => d.ord.1 _ je _)).mpr
    ⟨v,r,?_,fun i t => l i (d.ord.1 _ je _ t)⟩⟩
  intro q qm
  obtain ⟨i,is,a,at',rfl⟩ := mem_prod.mp (b _ _ _ w qm)
  exact pair_mem_prod.mpr ⟨(d.ord.sub je).1 _ sj _ is,at'⟩

def Decodes (Q : InternalForcing M) (t K : ZFSet.{u}) (G : Set Q.Conditions)
    (A : ZFSet.{u}) :=
  Simple t A ∧ ∀ x ∈ t, ∀ y ∈ t, x ∈ y →
    (pair x y ∈ A ↔ ∃ p ∈ G, pair (pair x y) p.val ∈ K)

theorem read_trace (C Q : InternalForcing M) {G : Set Q.Conditions}
    (s : K ⊆ prod (prod t t) C.carrier) :
    (∃ p ∈ Prefix.trace C Q G, pair x p.val ∈ K) ↔ ∃ p ∈ G, pair x p.val ∈ K := by
  constructor
  · rintro ⟨p,⟨q,h,e⟩,k⟩
    rw [← e] at k
    exact ⟨q,h,k⟩
  · rintro ⟨q,h,k⟩
    exact ⟨⟨q.val,(pair_mem_prod.mp (s k)).2⟩,⟨q,h,rfl⟩,k⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
end
