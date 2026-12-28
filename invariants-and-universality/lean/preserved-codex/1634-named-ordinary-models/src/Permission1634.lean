import PriorStage1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i x y z q d e r p f g s J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

def InThin (M q i z : ZFSet.{u}) :=
  ∃ u ∈ M, ∃ t ∈ M, Part M false q u ∧ Part M false u t ∧ pair i z ∈ t

def Stamped (b F y z : ZFSet.{u}) := ∃ x ∈ b, pair (pair y x) z ∈ F

def UnderBase (M L p q : ZFSet.{u}) :=
  ∃ u ∈ M, Part M true p u ∧ pair u q ∈ L

def Offered (P : Plain M a b c) (J i x y z p : ZFSet.{u}) :=
  EarlySign P J i x y z p true ∨ EarlySign P J i x y z p false

def ReadyAt (C : Comparison P O H) (J i y z q : ZFSet.{u}) :=
  ∀ x ∈ y, ∀ p : C.graph.Conditions, EarlierData M i p.val →
    UnderBase M P.locked.orderCode p.val q →
    ∃ t : C.graph.Conditions, C.graph.le t p ∧ EarlierData M i t.val ∧ Offered P J i x y z t.val

def ImagePermit (C : Comparison P O H) (F J i y z q : ZFSet.{u}) :=
  Stamped b F y z ∧ InThin M q i z ∧ ReadyAt C J i y z q

def Admits (C : Comparison P O H) (F J i A q d : ZFSet.{u}) :=
  (∃ z ∈ d, A = banAtom z) ∨ ∃ y ∈ b, ∃ z ∈ d, A = imageAtom y z ∧ ImagePermit C F J i y z q

theorem InThin.lower (h : InThin M p i z) (l : pair q p ∈ P.locked.orderCode) :
    InThin M q i z := by
  obtain ⟨m,n⟩ := pair_mem_prod.mp (P.locked.order_sub l)
  obtain ⟨u,um,t,_,⟨v,_,rfl⟩,⟨a,_,rfl⟩,k⟩ := h
  obtain ⟨_,a,_,b,_,_,_,_,rfl,eq,_,w⟩ := (P.q.order ⟨q,m⟩ ⟨_,n⟩).mp l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  obtain ⟨_,d,_,e,_,_,_,_,rfl,eq,s⟩ := w
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact ⟨_,b,_,e,⟨_,a,rfl⟩,⟨_,d,rfl⟩,s.2.1 k⟩

theorem ReadyAt.lower (h : ReadyAt C J i y z p) (l : pair q p ∈ P.locked.orderCode) :
    ReadyAt C J i y z q := by
  rintro x j t a ⟨u,m,b,d⟩
  exact h _ j t a ⟨u,m,b,order_mid P.locked d l⟩

theorem Admits.lower (h : Admits C F J i A p f) (l : pair q p ∈ P.locked.orderCode) (s : f ⊆ d) :
    Admits C F J i A q d := by
  rcases h with ⟨z,t,rfl⟩|⟨y,j,z,k,rfl,g,h,r⟩
  · exact .inl ⟨_,s t,rfl⟩
  exact .inr ⟨_,j,_,s k,rfl,g,h.lower (P := P) l,r.lower l⟩

theorem Admits.paint (h : Admits C F J i (imageAtom x z) q d) :
    x ∈ b ∧ z ∈ d ∧ ImagePermit C F J i x z q := by
  rcases h with ⟨_,_,e⟩|⟨_,a,_,t,e,k⟩
  · exact (image_ne_ban e).elim
  obtain ⟨rfl,rfl⟩ := image_inj e
  exact ⟨a,t,k⟩

end IU1634.Internal
