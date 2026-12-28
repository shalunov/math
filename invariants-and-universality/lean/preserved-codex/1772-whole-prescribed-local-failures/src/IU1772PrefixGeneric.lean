import IU1772PrefixLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def trace (P Q : InternalForcing M) (G : Set Q.Conditions) : Set P.Conditions :=
  {p | ∃ q ∈ G, q.val = p.val}

def Reduction (P Q : InternalForcing M) (p q : ZFSet.{u}) :=
  p ∈ P.carrier ∧ pair q p ∈ Q.orderCode ∧
    (∀ r ∈ P.carrier, pair q r ∈ Q.orderCode → pair p r ∈ P.orderCode) ∧
    ∀ r ∈ P.carrier, pair r p ∈ P.orderCode →
      ∃ s ∈ Q.carrier, pair s q ∈ Q.orderCode ∧ pair s r ∈ Q.orderCode

theorem complete_generic (W : Space M) (P Q : InternalForcing M)
    (sub : P.carrier ⊆ Q.carrier) (ord : P.orderCode ⊆ Q.orderCode)
    (red : ∀ q ∈ Q.carrier, ∃ p, Reduction P Q p q)
    {G : Set Q.Conditions} (h : Generic Q G) : Generic P (trace P Q G) := by
  have above {r : Q.Conditions} (hr : r ∈ G) {p} (hp : p ∈ P.carrier)
      (le : pair r.val p ∈ Q.orderCode) : (⟨_,hp⟩ : P.Conditions) ∈ trace P Q G :=
    ⟨⟨_,sub hp⟩,h.upward hr le,rfl⟩
  constructor
  · obtain ⟨q,k⟩ := h.nonempty
    obtain ⟨p,hp,l,_⟩ := red _ q.property
    exact ⟨_,above k hp l⟩
  · rintro a b ⟨v,hv,ev⟩ ⟨w,hw,ew⟩
    obtain ⟨r,hr,l,k⟩ := h.directed hv hw
    obtain ⟨p,hp,m,u,_⟩ := red _ r.property
    unfold InternalForcing.le at l k
    rw [ev] at l
    rw [ew] at k
    exact ⟨_,above hr hp m,u _ a.property l,u _ b.property k⟩
  · rintro a b ⟨v,hv,ev⟩ l
    exact above hv b.property (by rw [ev]; exact ord l)
  intro D dm hD dense
  have v := two dm Q.order_mem
  obtain ⟨Y,ym,k⟩ := select W Q.carrier_mem v (Test.someIn W (parameter v 0)
    (Test.edge W input.up Slot.new (parameter v 1).up))
  have d (q : Q.Conditions) : ∃ s, Q.le s q ∧ s.val ∈ Y := by
    obtain ⟨p,hp,_,_,z⟩ := red _ q.property
    obtain ⟨r,l,m⟩ := dense ⟨_,hp⟩
    obtain ⟨s,hs,le,a⟩ := z _ r.property l
    exact ⟨⟨_,hs⟩,le,(k _).mpr ⟨hs,_,m,a⟩⟩
  obtain ⟨q,hq,y⟩ := h.meets ym (fun _ m => ((k _).mp m).1) d
  obtain ⟨p,hp,l⟩ := ((k _).mp y).2
  exact ⟨_,above hq (hD hp) l,hp⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
