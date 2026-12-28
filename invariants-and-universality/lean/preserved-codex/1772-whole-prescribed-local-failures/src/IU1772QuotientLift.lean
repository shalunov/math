import IU1772QuotientProject
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P Q : InternalForcing M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ) (im : i ∈ M)
local notation "A₀" => together W P Q
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "F₁" => graph M C₁ (InternalForcing.carrier P)
variable {H : Set (Prefix.stage d im).Conditions}
local notation "Ga" => baseFilter A₀ Q₁ H
local notation "Gp" => front W P Q Ga
theorem swap (s : i ⊆ e) (o : OrdinalSet i) (a : p ∈ P.carrier)
    (b : r ∈ P.carrier) (l : pair r p ∈ P.orderCode)
    (m : pair (pair p x) f ∈ C₁) :
    pair (pair r x) f ∈ C₁ ∧
      pair (pair (pair r x) f) (pair (pair p x) f) ∈ (Q₁).orderCode := by
  obtain ⟨h,u,v,_⟩ := (stage_iff d im s).mp m
  have k : x ∈ Q.carrier := (pair_mem_prod.mp h).2
  have c : pair r x ∈ (A₀).carrier := pair_mem_prod.mpr ⟨b,k⟩
  have w := (together_le W P Q b k a k).mpr ⟨l,Q.refl ⟨x,k⟩⟩
  have m' : pair (pair r x) f ∈ C₁ := assemble d s o c u v
    (fun _ _ _ _ l _ _ z => ⟨_,_,m,w,fun _ h => h,l,z⟩)
  exact ⟨m',(stage_order d m' m).mpr ⟨w,fun _ h => h⟩⟩

theorem projection (s : i ⊆ e) (o : OrdinalSet i) :
    Projects P Q₁ F₁ H Gp := by
  refine ⟨?_,fun _ k _ m => over_front W P Q d im k m,?_⟩
  · intro q h
    obtain ⟨p,l⟩ := parts W P Q d im q
    have y := (projects_iff W P Q d im (q := q) (p := p)).mpr l
    exact ⟨_,over_front W P Q d im (p := p) h y,y⟩
  intro q p u k l
  obtain ⟨b,bm,f,w⟩ := (projects_iff W P Q d im (q := q) (p := p)).mp k
  have v : pair (pair p.val b) f ∈ C₁ := w ▸ q.property
  obtain ⟨m,r⟩ := swap W P Q d im s o p.property u.property l v
  let z : (Q₁).Conditions := ⟨_,m⟩
  refine ⟨z,?_,(projects_iff W P Q d im (q := z) (p := u)).mpr ⟨b,bm,f,rfl⟩⟩
  rw [← w] at r
  exact r

theorem projected (s : i ⊆ e) (o : OrdinalSet i) (g : Generic Q₁ H) : Generic P Gp :=
  front_generic W P Q (base_generic d s o g)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
end
