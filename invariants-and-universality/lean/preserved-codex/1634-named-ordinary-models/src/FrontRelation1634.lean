import PrefixDemand1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z q d e r p f g u J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

def FrontData (M i p u : ZFSet.{u}) :=
  ∃ q ∈ M, ∃ h ∈ M, ∃ g ∈ M, ∃ r ∈ M, ∃ s ∈ M, ∃ t ∈ M,
    p = pair q h ∧ h = pair g r ∧ Cut M i r s ∧ t = pair g s ∧ u = pair q t

include B in
theorem GView.front_data (h : GView C q d e r) (im : i ∈ M) :
    FrontData M i (GData q d e r) u ↔ u = Front M i q d e r := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,t,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    rw [trunc_eq B t h.entries.1 h.entries.2.1]
    rfl
  rintro rfl
  have g := B.space.pairing h.dom h.edges
  have t := trunc_in B im h.entries.1
  exact ⟨_,h.base_mem,_,B.space.pairing g h.entries.1,_,g,_,h.entries.1,_,t,_,
    B.space.pairing g t,rfl,rfl,trunc_cut M i r,rfl,rfl⟩

def Need (i x y z : ZFSet.{u}) := pair (pair i (pair x y)) z

def Needs (b c : ZFSet.{u}) := prod (prod c (prod b b)) b

def Answered (M U V k p : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ u ∈ M, ∃ t ∈ M, ∃ z ∈ M, ∃ w ∈ M,
    k = pair t z ∧ t = pair i u ∧ FrontData M i p w ∧
    (pair k w ∈ U ∨ pair k w ∈ V)

def Answers (C : Comparison P O H) (J X : ZFSet.{u}) :=
  relation (Needs b c) C.graph.carrier
    (Answered M (EarlyRow P J X true) (EarlyRow P J X false))

include B v in
theorem answers_in (C : Comparison P O H) (jm : J ∈ M) (k : RawSpace P X) :
    Answers C J X ∈ M := by
  have m := v.second.1
  have w := B.space.prod (B.space.prod v.third.1 (B.space.prod m m)) m
  have a := two (early_in B m v.third.1 jm k true) (early_in B m v.third.1 jm k false)
  have u := (a.cons C.graph.carrier_mem).cons w
  apply relation_mem B.space w C.graph.carrier_mem a
  unfold Answered FrontData Cut
  space_def B.space u

include B v in
theorem answer_iff (k : RawSpace P X) (p : C.graph.Conditions)
    (ic : i ∈ c) (xb : x ∈ b) (yb : y ∈ b) (zb : z ∈ b) :
    pair (Need i x y z) p.val ∈ Answers C J X ↔ PriorSign P J i x y z p.val := by
  obtain ⟨q,d,e,r,a,h⟩ := graph_view C p.property
  have im := B.transitive v.third.1 ic
  have bm := v.second.1
  have l := B.space.pairing (B.transitive bm xb) (B.transitive bm yb)
  have t := h.front B v ic
  have u := t.raw k
  have corr {s : Bool} : pair (Need i x y z) (Front M i q d e r) ∈ EarlyRow P J X s ↔
      EarlySign P J i x y z (Front M i q d e r) s := by
    unfold Front
    rw [← row_iff B bm v.third.1 ic xb yb zb u]
    refine ⟨fun o => ⟨_,l,_,B.space.pairing im l,rfl,rfl,o⟩,?_⟩
    rintro ⟨_,_,_,_,rfl,rfl,m⟩
    exact m
  have pc := p.property
  rw [a] at pc ⊢
  rw [prior_sign_iff]
  constructor
  · intro u'
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,eq,rfl,g,m⟩ := rel_mem.mp u'
    obtain ⟨l,rfl⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    obtain rfl := (h.front_data B im).mp g
    exact m.imp corr.mp corr.mp
  intro a
  exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ic,pair_mem_prod.mpr ⟨xb,yb⟩⟩,zb⟩,pc,
    _,im,_,l,_,B.space.pairing im l,_,B.transitive bm zb,_,B.transitive k.mem u,
    rfl,rfl,(h.front_data B im).mpr rfl,a.imp corr.mpr corr.mpr⟩

end IU1634.Internal
