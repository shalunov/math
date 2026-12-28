import GraphView1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c O H q p d e r i j z x y t : ZFSet.{u}} {P : Plain M a b c}
    (B : Ground M l)

def Trunc (M i r : ZFSet.{u}) :=
  ZFSet.sep (fun z => ∃ j ∈ M, ∃ x ∈ M, z = pair j x ∧ j ∈ i) r

theorem trunc_mem (jm : j ∈ M) (xm : x ∈ M) :
    pair j x ∈ Trunc M i r ↔ pair j x ∈ r ∧ j ∈ i := by
  refine mem_sep.trans (and_congr_right (fun _ => ⟨?_,fun h => ⟨j,jm,x,xm,rfl,h⟩⟩))
  rintro ⟨_,_,_,_,a,b⟩
  exact (pair_inj.mp a).1.symm ▸ b

theorem trunc_mono (M i : ZFSet.{u}) (h : r ⊆ t) : Trunc M i r ⊆ Trunc M i t :=
  fun _ m => mem_sep.mpr ⟨h (mem_sep.mp m).1,(mem_sep.mp m).2⟩

theorem trunc_cut (M i r : ZFSet.{u}) : Cut M i r (Trunc M i r) :=
  ⟨fun _ m => (mem_sep.mp m).1,fun _ jm _ xm h => (trunc_mem jm xm).trans (and_iff_right h)⟩

include B in
theorem trunc_in (im : i ∈ M) (rm : r ∈ M) : Trunc M i r ∈ M :=
  B.sep rm (by internal_def)

include B in
theorem trunc_eq (h : Cut M i r z) (rm : r ∈ M) (s : r ⊆ prod c (atoms b)) :
    z = Trunc M i r := by
  have iff (u) (m : u ∈ r) : u ∈ z ↔ u ∈ Trunc M i r := by
    obtain ⟨j,_,v,_,rfl⟩ := mem_prod.mp (s m)
    have n := B.transitive (B.transitive rm m) (mem_pair.mpr (.inr rfl))
    have a := B.transitive n (mem_pair.mpr (.inl rfl))
    have b := B.transitive n (mem_pair.mpr (.inr rfl))
    exact (h.2 j a v b m).trans ((trunc_cut M i r).2 _ a _ b m).symm
  exact ZFSet.ext fun _ => ⟨fun e => (iff _ (h.1 e)).mp e,
    fun e => (iff _ (mem_sep.mp e).1).mpr e⟩

def Front (M i q d e r : ZFSet.{u}) := GData q d e (Trunc M i r)

def Passes (M O H q d e r : ZFSet.{u}) :=
  ∀ i ∈ M, ∀ x ∈ M, pair i x ∈ r →
    pair (pair i x) (Front M i q d e r) ∈ O ∧
    ∀ y ∈ M, pair i y ∈ r → pair (pair (pair i x) y) (Front M i q d e r) ∈ H

include B in
theorem passes_iff (qm : q ∈ M) (dm : d ∈ M) (em : e ∈ M) (h : Support M c b a r) :
    Legal M O H q (pair d e) r ↔ Passes M O H q d e r := by
  constructor
  · intro l i im x xm m
    obtain ⟨t,_,u,_,_,rfl,_,_,rfl,k⟩ := l i im x xm m
    rw [trunc_eq B u h.1 h.2.1] at k
    exact k
  intro l i im x xm m
  have n := trunc_in B im h.1
  have v := B.space.pairing (B.space.pairing dm em) n
  exact ⟨_,n,trunc_cut M i r,_,v,rfl,_,B.space.pairing qm v,rfl,l i im x xm m⟩

/-- Each signed incidence set is downward closed on the raw prefix order. -/
def LowerSigns (P : InternalForcing M) (c b O H : ZFSet.{u}) :=
  ∀ {p q d e r f g s i x y : ZFSet.{u}}, d ∈ M → e ∈ M → r ∈ M →
    d ⊆ b → e ⊆ prod b b → r ⊆ prod c (atoms b) →
    pair q p ∈ P.orderCode → Induces d e f g → s ⊆ r →
    (pair (pair i x) (GData p f g s) ∈ O → pair (pair i x) (GData q d e r) ∈ O) ∧
    (pair (pair (pair i x) y) (GData p f g s) ∈ H → pair (pair (pair i x) y) (GData q d e r) ∈ H)

end IU1634.Internal
