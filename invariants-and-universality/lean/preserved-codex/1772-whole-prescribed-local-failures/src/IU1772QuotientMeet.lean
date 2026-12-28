import IU1772QuotientFiber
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

def Locate (P Q : InternalForcing M) (F A : ZFSet.{u}) :=
  ZFSet.sep (fun q => ∃ p ∈ P.carrier, pair q p ∈ F ∧ ∃ r ∈ Q.carrier,
    pair q r ∈ Q.orderCode ∧ ∃ y ∈ P.carrier, pair p y ∈ P.orderCode ∧ pair r y ∈ A) Q.carrier

theorem locate_mem (W : Space M) (P Q : InternalForcing M) (fm : F ∈ M) (am : A ∈ M) :
    Locate P Q F A ∈ M := by
  have v := ((((two fm am).cons P.carrier_mem).cons P.order_mem).cons
    Q.carrier_mem).cons Q.order_mem
  exact sep_mem W Q.carrier_mem v _ (Test.someIn W (parameter v 3)
    ((Test.edge W input.up Slot.new (parameter v 4).up).and
      (Test.someIn W (parameter v 1).up ((Test.edge W input.up.up Slot.new
        (parameter v 0).up.up).and (Test.someIn W (parameter v 3).up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up).and
          (Test.edge W Slot.new.up Slot.new (parameter v 5).up.up.up)))))))

def Projects (P Q : InternalForcing M) (F : ZFSet.{u}) (H : Set Q.Conditions)
    (G : Set P.Conditions) :=
  (∀ q ∈ H, ∃ p ∈ G, pair q.val p.val ∈ F) ∧
  (∀ q ∈ H, ∀ p : P.Conditions, pair q.val p.val ∈ F → p ∈ G) ∧
  ∀ q : Q.Conditions, ∀ p u : P.Conditions, pair q.val p.val ∈ F → P.le u p →
    ∃ r : Q.Conditions, Q.le r q ∧ pair r.val u.val ∈ F

variable (P Q : InternalForcing M) (B : GroundZF M) (fm : F ∈ M)
    {G : Set P.Conditions} (g : Generic P G) {H : Set Q.Conditions}
local notation "D₀" => slice P Q B fm g
local notation "H₀" => rest P Q B fm g H
local notation "back₀" => back P Q B fm g
local notation "ord₀" => order P Q B fm g
local notation "mem₀" => member P Q B fm g

theorem meets (gen : Generic Q H) (proj : Projects P Q F H G)
    (am : A ∈ extension P G)
    (dense : ∀ p : (D₀).Conditions, ∃ q, (D₀).le q p ∧ q.val ∈ A) :
    ∃ p ∈ H₀, p.val ∈ A := by
  have W := ground_space P B
  have hf (p : Q.Conditions) (hp : p ∈ H) : p.val ∈ (D₀).carrier :=
    (mem₀).mpr ⟨p.property,proj.1 p hp⟩
  obtain ⟨X,xm,_,d⟩ := reading P B g Q.carrier_mem am
  obtain ⟨q,qh,hit|no⟩ := meet_or_avoid W gen (locate_mem W P Q fm xm)
  · obtain ⟨_,p,pm,a,r,rm,b,y,ym,l,w⟩ := mem_sep.mp hit
    have pg := proj.2.1 q qh ⟨p,pm⟩ a
    have rh : (⟨r,rm⟩ : Q.Conditions) ∈ H := gen.upward qh b
    have yg : (⟨y,ym⟩ : P.Conditions) ∈ G := g.upward pg l
    exact ⟨⟨r,hf _ rh⟩,rh,(d _ rm).mpr ⟨_,yg,w⟩⟩
  let q' : (D₀).Conditions := ⟨_,hf q qh⟩
  obtain ⟨r,b,m⟩ := dense q'
  obtain ⟨rm,p,pg,ep⟩ := (mem₀).mp r.property
  obtain ⟨y,yg,w⟩ := (d _ rm).mp m
  obtain ⟨u,_,up,uy⟩ := g.directed pg yg
  obtain ⟨s,sr,k⟩ := proj.2.2 (back₀ r) p u ep up
  have rq : Q.le (back₀ r) q := (order P Q B fm g (p := r) (q := q')).mp b
  exact (no s (Q.trans sr rq) (mem_sep.mpr ⟨s.property,_,u.property,k,_,rm,sr,
    _,y.property,uy,w⟩)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
end
