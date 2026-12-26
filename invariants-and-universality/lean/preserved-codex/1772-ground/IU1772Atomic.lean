import IU1772Decode
/-! Identification of the two atomic forcing relations, before evaluation. -/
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

open EastonGround EastonBV EastonBV.Name
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Stage
variable (S : Stage P)

theorem mem_step (σ τ : ZFSet.{u}) (p : P)
    (ih : ∀ y t, S.Entry τ y t → ∀ s : P,
      condition s ≤ beq (S.decode σ) (S.decode y) ↔
        AtomicForcesEq S.forcing (S.iso s) σ y) :
    condition p ≤ mem (S.decode σ) (S.decode τ) ↔
      AtomicForcesMem S.forcing (S.iso p) σ τ := by
  rw [S.mem_decode,atomicForcesMem_iff]
  constructor
  · intro h q
    obtain ⟨q,rfl⟩ := S.iso.surjective q
    intro hq
    obtain ⟨s,hs,y,t,he,st,eq⟩ := h q ((S.le _ _).mp hq)
    exact ⟨S.iso s,y,S.iso t,(S.le _ _).mpr hs,he,(S.le _ _).mpr st,
      (ih y t he s).mp eq⟩
  · intro h q hq
    obtain ⟨s,y,t,hs,he,st,eq⟩ := h (S.iso q) ((S.le _ _).mpr hq)
    obtain ⟨s,rfl⟩ := S.iso.surjective s
    obtain ⟨t,rfl⟩ := S.iso.surjective t
    exact ⟨s,(S.le _ _).mp hs,y,t,he,(S.le _ _).mp st,(ih y t he s).mpr eq⟩

theorem sub_step (σ τ : ZFSet.{u}) (p : P)
    (ih : ∀ x r, S.Entry σ x r → ∀ y t, S.Entry τ y t → ∀ s : P,
      condition s ≤ beq (S.decode x) (S.decode y) ↔
        AtomicForcesEq S.forcing (S.iso s) x y) :
    condition p ≤ sub (S.decode σ) (S.decode τ) ↔
      ∀ (x : ZFSet.{u}) (r : S.forcing.Conditions), ZFSet.pair x r.val ∈ σ →
      ∀ q : S.forcing.Conditions, S.forcing.le q (S.iso p) → S.forcing.le q r →
      AtomicForcesMem S.forcing q x τ := by
  rw [S.sub_decode]
  constructor
  · intro h x r he q
    obtain ⟨r,rfl⟩ := S.iso.surjective r
    obtain ⟨q,rfl⟩ := S.iso.surjective q
    intro qp qr
    exact (S.mem_step x τ q (ih x r he)).mp (h x r he q ((S.le _ _).mp qp) ((S.le _ _).mp qr))
  · intro h x r he q qp qr
    exact (S.mem_step x τ q (ih x r he)).mpr (h x (S.iso r) he (S.iso q)
      ((S.le _ _).mpr qp) ((S.le _ _).mpr qr))

theorem eq_step (σ τ : ZFSet.{u}) (p : P) :
    condition p ≤ beq (S.decode σ) (S.decode τ) ↔
      AtomicForcesEq S.forcing (S.iso p) σ τ := by
  rw [beq_iff,le_inf_iff,atomicForcesEq_iff]
  exact and_congr
    (S.sub_step σ τ p (fun x r hx y t hy s => eq_step x y s))
    (S.sub_step τ σ p (fun x r hx y t hy s => eq_step x y s))
termination_by max σ.rank τ.rank
decreasing_by
  · exact max_lt ((child_rank hx).trans_le (le_max_left _ _))
      ((child_rank hy).trans_le (le_max_right _ _))
  · exact max_lt ((child_rank hx).trans_le (le_max_right _ _))
      ((child_rank hy).trans_le (le_max_left _ _))

theorem mem_step_iff (σ τ : ZFSet.{u}) (p : P) :
    condition p ≤ mem (S.decode σ) (S.decode τ) ↔
      AtomicForcesMem S.forcing (S.iso p) σ τ :=
  S.mem_step σ τ p (fun y _ _ s => S.eq_step σ y s)

def generic {G : Set S.forcing.Conditions} (hG : Generic S.forcing G) :
    Internal.Generic P {D | S.groundSet D ∈ S.M} where
  G := {p | S.iso p ∈ G}
  inhabited := by
    obtain ⟨p,hp⟩ := hG.nonempty
    obtain ⟨p,rfl⟩ := S.iso.surjective p
    exact ⟨p,hp⟩
  up := fun {p q} h hp => hG.upward hp ((S.le p q).mpr h)
  directed := by
    intro p q hp hq
    obtain ⟨t,ht,tp,tq⟩ := hG.directed hp hq
    obtain ⟨t,rfl⟩ := S.iso.surjective t
    exact ⟨t,ht,(S.le _ _).mp tp,(S.le _ _).mp tq⟩
  meets := fun D hd dense => meets hG D hd dense

variable {S} {G : Set S.forcing.Conditions} (hM : ModelsGround S.M) (hG : Generic S.forcing G)
include hM in
theorem true_eq {σ τ : ZFSet.{u}} (hs : σ ∈ S.M) (ht : τ ∈ S.M) :
    val S.forcing G σ = val S.forcing G τ ↔
    (S.generic hG).point.sees (beq (S.decode σ) (S.decode τ)) := by
  rw [ground_atomic_eq S.forcing hM hG hs ht]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨p,rfl⟩ := S.iso.surjective p
    exact ⟨p,hp,(S.eq_step σ τ p).mpr h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨S.iso p,hp,(S.eq_step σ τ p).mp h⟩

include hM in
theorem true_mem {σ τ : ZFSet.{u}} (hs : σ ∈ S.M) (ht : τ ∈ S.M) :
    val S.forcing G σ ∈ val S.forcing G τ ↔
    (S.generic hG).point.sees (mem (S.decode σ) (S.decode τ)) := by
  rw [ground_atomic_mem S.forcing hM hG hs ht]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨p,rfl⟩ := S.iso.surjective p
    exact ⟨p,hp,(S.mem_step_iff σ τ p).mpr h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨S.iso p,hp,(S.mem_step_iff σ τ p).mp h⟩
end Stage
end MixedBV.Ground
end
