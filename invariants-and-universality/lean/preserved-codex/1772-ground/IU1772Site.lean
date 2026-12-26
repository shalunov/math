import IUActualGround
/-! Exact codes for a preorder, including the non-separative case. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

structure Coding (P : Type u) where
  tag : P → ZFSet.{u}
  inj : Function.Injective tag

namespace Coding
variable (C : Coding P)
def carrier : ZFSet.{u} := ZFSet.range C.tag
def orderCode : ZFSet.{u} := ZFSet.range fun x : {x : P × P // x.1 ≤ x.2} =>
  ZFSet.pair (C.tag x.val.1) (C.tag x.val.2)

omit [Preorder P] in
theorem tag_mem (p : P) : C.tag p ∈ C.carrier := ZFSet.mem_range_self p
theorem pair_iff (p q : P) :
    ZFSet.pair (C.tag p) (C.tag q) ∈ C.orderCode ↔ p ≤ q := by
  rw [orderCode,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨r,s⟩,le⟩,h⟩
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp h
    exact (C.inj a) ▸ (C.inj b) ▸ le
  · exact fun h => ⟨⟨(p,q),h⟩,rfl⟩

def equiv : P ≃ ↥C.carrier :=
  Equiv.ofBijective (fun p => ⟨C.tag p,C.tag_mem p⟩) ⟨fun _ _ e =>
    C.inj (congrArg Subtype.val e), by
    rintro ⟨x,h⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨p,rfl⟩⟩
end Coding

/-- A transitive ground containing just the two concrete forcing codes.
No name closure, genericity or elementary-equivalence field. -/
structure Stage (P : Type u) [Preorder P] where
  code : Coding P
  M : ZFSet.{u}
  down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M
  carrier_mem : code.carrier ∈ M
  order_mem : code.orderCode ∈ M

namespace Stage
variable (S : Stage P)
def forcing : InternalForcing S.M where
  down := S.down
  carrier := S.code.carrier
  orderCode := S.code.orderCode
  carrier_mem := S.carrier_mem
  order_mem := S.order_mem
  order_sub := by
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact ZFSet.pair_mem_prod.mpr ⟨S.code.tag_mem _,S.code.tag_mem _⟩
  refl := by
    intro p
    obtain ⟨q,rfl⟩ := S.code.equiv.surjective p
    exact (S.code.pair_iff q q).mpr le_rfl
  trans := by
    intro p q r
    obtain ⟨i,rfl⟩ := S.code.equiv.surjective p
    obtain ⟨j,rfl⟩ := S.code.equiv.surjective q
    obtain ⟨k,rfl⟩ := S.code.equiv.surjective r
    intro h h'
    exact (S.code.pair_iff i k).mpr
      (((S.code.pair_iff i j).mp h).trans ((S.code.pair_iff j k).mp h'))

abbrev iso : P ≃ S.forcing.Conditions := S.code.equiv
theorem le (p q : P) : S.forcing.le (S.iso p) (S.iso q) ↔ p ≤ q := S.code.pair_iff p q
def groundSet (D : Set P) : ZFSet.{u} := ZFSet.range fun p : D => S.code.tag p.val

theorem mem_groundSet (D : Set P) (p : P) : S.code.tag p ∈ S.groundSet D ↔ p ∈ D := by
  rw [groundSet,ZFSet.mem_range]
  exact ⟨fun ⟨q,h⟩ => S.code.inj h ▸ q.property,fun h => ⟨⟨p,h⟩,rfl⟩⟩

variable {S} {G : Set S.forcing.Conditions}
theorem meets (hG : Generic S.forcing G) (D : Set P) (hd : S.groundSet D ∈ S.M)
    (dense : ∀ p, ∃ q ≤ p, q ∈ D) : ∃ p, S.iso p ∈ G ∧ p ∈ D := by
  have sub : S.groundSet D ⊆ S.forcing.carrier := by
    intro x hx
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hx
    exact S.code.tag_mem _
  obtain ⟨p,hp,h⟩ := hG.meets hd sub (by
    intro p
    obtain ⟨p,rfl⟩ := S.iso.surjective p
    obtain ⟨q,hq,he⟩ := dense p
    exact ⟨S.iso q,(S.le q p).mpr hq,(S.mem_groundSet D q).mpr he⟩)
  obtain ⟨p,rfl⟩ := S.iso.surjective p
  exact ⟨p,hp,(S.mem_groundSet D p).mp h⟩
end Stage
end MixedBV.Ground
end
