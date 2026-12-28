import LockedUnion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {T V K I S : ZFSet.{u}}
    (h : IsLocked M T V K P)

structure DirectedIn (P : InternalForcing M) (I : ZFSet.{u}) : Prop where
  mem : I ∈ M
  sub : I ⊆ P.carrier
  direct : ∀ p ∈ I, ∀ q ∈ I, ∃ z ∈ I, pair z p ∈ P.orderCode ∧ pair z q ∈ P.orderCode

def Part (M : ZFSet.{u}) (b : Bool) (p d : ZFSet.{u}) :=
  match b with
  | true => ∃ e ∈ M, p = pair d e
  | false => ∃ e ∈ M, p = pair e d

theorem part_unique {b : Bool} {p d r : ZFSet.{u}}
    (u : Part M b p d) (w : Part M b p r) : d = r := by
  cases b <;> obtain ⟨_,_,rfl⟩ := u <;> obtain ⟨_,_,e⟩ := w
  · exact (pair_inj.mp e).2
  exact (pair_inj.mp e).1

theorem part_le {b : Bool} {p q d r : ZFSet.{u}}
    (u : Part M b p d) (w : Part M b q r) (k : LockedLe M V p q) : RowLe M V d r := by
  obtain ⟨x,xm,y,ym,z,zm,t,tm,rfl,rfl,j,l⟩ := k
  cases b
  · rw [part_unique u (show Part M false _ _ from ⟨x,xm,rfl⟩),
      part_unique w (show Part M false _ _ from ⟨z,zm,rfl⟩)]
    exact l
  rw [part_unique u (show Part M true _ _ from ⟨y,ym,rfl⟩),
    part_unique w (show Part M true _ _ from ⟨t,tm,rfl⟩)]
  exact j

theorem row_pair {d r e t : ZFSet.{u}} (h : RowLe M V (pair d r) (pair e t)) :
    Locks V d r e t := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,l⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp a
  obtain ⟨rfl,rfl⟩ := pair_inj.mp b
  exact l

variable (g : DirectedIn P I)

include B h g in
theorem project_tier (b : Bool) (ht : T ∈ M) (hv : V ∈ M) (hs : S ∈ M)
    (stage : ∀ p ∈ I, ∃ d, Part M b p d ∧ Row M T V S d) :
    ∃ F, RowFamily M T V S I F ∧ ∀ p d r, AtTier M F p d r → Part M b p (pair d r) := by
  obtain ⟨V',m,v⟩ := rows B.space ht hv hs
  let F := relation I V' (Part M b)
  have im := g.mem
  have fm : F ∈ M := by
    apply B.rel im m
    cases b <;> simp only [Part] <;> internal_def
  have u (p d r) (a : AtTier M F p d r) : Part M b p (pair d r) := by
    obtain ⟨_,_,z,rfl⟩ := a
    exact (rel_mem.mp z).2.2
  have total (p) (i : p ∈ I) :
      ∃ d ∈ M, ∃ r ∈ M, AtTier M F p d r ∧ Tier M T V S d r := by
    obtain ⟨x,a,k⟩ := stage p i
    have xc := (v _).mpr k
    obtain ⟨d,dm,r,rm,rfl,t⟩ := k
    exact ⟨d,dm,r,rm,⟨_,B.space.pairing dm rm,rel_mem.mpr ⟨i,xc,a⟩,rfl⟩,t⟩
  have le {p q} (i : p ∈ I) (j : q ∈ I) (e : pair p q ∈ P.orderCode) :=
    (h.order ⟨p,g.sub i⟩ ⟨q,g.sub j⟩).mp e
  refine ⟨F,⟨im,fm,total,?_,?_⟩,u⟩
  · intro p d r d' r' x y
    exact pair_inj.mp (part_unique (u _ _ _ x) (u _ _ _ y))
  intro p i q j d r d' r' a c
  obtain ⟨z,l,y,w⟩ := g.direct p i q j
  obtain ⟨e,em,t,tm,k,_⟩ := total z l
  exact ⟨z,l,e,em,t,tm,k,row_pair (part_le (u _ _ _ k) (u _ _ _ a) (le l i y)),
    row_pair (part_le (u _ _ _ k) (u _ _ _ c) (le l j w))⟩

end IU1634.Internal
