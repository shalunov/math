import IU1772ReachCheck
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


def Limited (P : InternalForcing M) (G : Set P.Conditions) (x : ZFSet.{u}) :=
  ∃ m, Quiet P G m x

theorem start (o : OrdinalSet x) : Limited P G x := ⟨0,ordinal_quiet o⟩

theorem align (h : Limited P G x) (j : Limited P G y) :
    ∃ m, Quiet P G m x ∧ Quiet P G m y := by
  obtain ⟨k,a⟩ := h
  obtain ⟨l,b⟩ := j
  exact ⟨max k l,a.raise (le_max_left ..),b.raise (le_max_right ..)⟩

theorem Limited.down (h : Limited P G x) (l : y ∈ x) : Limited P G y := by
  obtain ⟨_,k⟩ := h
  exact ⟨_,k.down l⟩

theorem Limited.sub (h : Limited P G x) (l : y ⊆ x) : Limited P G y := by
  obtain ⟨_,k⟩ := h
  exact ⟨_,grow (fun _ a => k.down (l a))⟩

theorem Limited.pow (h : Limited P G x) (l : ∀ z ∈ y, z ⊆ x) : Limited P G y := by
  obtain ⟨_,k⟩ := h
  exact ⟨_,grow (fun _ a => grow (fun _ b => k.down (l _ a b)))⟩

theorem Limited.sunion (h : Limited P G x) : Limited P G (sUnion x) := by
  obtain ⟨m,k⟩ := h
  refine ⟨m+1,grow ?_⟩
  intro y l
  obtain ⟨z,a,b⟩ := mem_sUnion.mp l
  exact (k.down a).down b

theorem Limited.double (h : Limited P G x) (j : Limited P G y) :
    Limited P G ({x,y} : ZFSet.{u}) := by
  obtain ⟨_,k,l⟩ := align h j
  exact ⟨_,k.double l⟩

theorem Limited.prod (h : Limited P G x) (j : Limited P G y) : Limited P G (ZFSet.prod x y) := by
  obtain ⟨m,k,l⟩ := align h j
  refine ⟨m+1,grow ?_⟩
  intro z u
  obtain ⟨a,p,b,q,rfl⟩ := mem_prod.mp u
  exact (k.down p).ordered (l.down q)

theorem Limited.check (h : Limited P G x) (j : Limited P G Q.carrier) :
    Limited P G (checkName Q x) := by
  obtain ⟨_,k,l⟩ := align h j
  exact ⟨_,k.check l⟩

theorem Limited.values (h : Limited P G F) (l : ∀ y ∈ Y, ∃ x, pair x y ∈ F) :
    Limited P G Y := by
  obtain ⟨m,k⟩ := h
  refine ⟨m+1,grow ?_⟩
  intro y u
  obtain ⟨x,p⟩ := l _ u
  exact k.second p

theorem Limited.flipped (h : Limited P G F) (l : ∀ y ∈ Y, ∃ x, CheckFormula.Flip M F x y) :
    Limited P G Y := by
  obtain ⟨m,k⟩ := h
  refine ⟨m+1,grow ?_⟩
  intro y u
  obtain ⟨x,v,_,p,rfl⟩ := l _ u
  exact (k.second p).ordered (k.first p)

theorem Limited.domain (h : Limited P G F) (l : ∀ x ∈ X, ∃ y, pair x y ∈ F) :
    Limited P G X := by
  obtain ⟨m,k⟩ := h
  refine ⟨m+1,grow ?_⟩
  intro x u
  obtain ⟨y,p⟩ := l _ u
  exact k.first p

theorem Limited.graphs (B : GroundZF M) (cm : C ∈ M) (a : Limited P G C)
    (xm : X ∈ M) (h : Limited P G X)
    (l : ∀ F ∈ Y, ∃ x ∈ X, CheckFormula.LeastGraph M C x F) : Limited P G Y := by
  let Q₀ : InternalForcing M := {
    down := P.down
    carrier := C
    orderCode := ZFSet.prod C C
    carrier_mem := cm
    order_mem := (ground_space P B).prod cm cm
    order_sub := fun _ u => u
    refl := fun p => pair_mem_prod.mpr ⟨p.property,p.property⟩
    trans := fun {p _ r} _ _ => pair_mem_prod.mpr ⟨p.property,r.property⟩
  }
  obtain ⟨m,k,u⟩ := align h a
  refine ⟨m+2,grow ?_⟩
  intro F e
  obtain ⟨x,p,r⟩ := l _ e
  exact grow (children (B.basic.checkFragment P) Q₀ (P.down xm p) (k.down p) u r)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end
