import MBV.BdNames

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
namespace Wood
variable {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage
local notation "T" => S (succ θ)
local notation "A" => S θ
local notation "J" => Branch ρ θ
local notation "X" => V × T × List J

/-- A root address, initial table label, and finite word have the same
cardinality as the original vertex roster. -/
private theorem address_count (hi : ℵ₀ ≤ θ) (lt : θ < ρ) : #X = #V := by
  have hr := hi.trans lt.le
  have sq := (mul_eq_max hr hr).trans (max_self ρ)
  have ht : #T ≤ ρ := (mk_ord_toType _).trans_le (Order.succ_le_of_lt lt)
  have size : #J ≤ ρ := by
    unfold Branch
    simp only [mk_sum,mk_prod,Cardinal.lift_id]
    exact Cardinal.add_le_of_le hr ((mk_ord_toType _).trans_le lt.le)
      ((mul_le_mul' (mk_ord_toType ρ).le ht).trans_eq sq)
  have words : #(List J) ≤ ρ := (mk_list_le_max _).trans (max_le hr size)
  apply le_antisymm
  · simp only [mk_prod,Cardinal.lift_id]
    apply LE.le.trans _ (mk_ord_toType _).ge
    exact (mul_le_mul' (mk_ord_toType ρ).le ((mul_le_mul' ht words).trans_eq sq)).trans_eq sq
  obtain ⟨t⟩ : Nonempty T := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le (hi.trans (le_succ θ))).ne')
  exact mk_le_of_injective (show Function.Injective (fun x : V => (x,t,([] : List J))) from
    fun _ _ e => (Prod.mk.inj e).1)

/-- Words are stored newest letter first. A branch of the second sort
resets both the label and the local path while retaining the full ancestry. -/
theorem layout_exists (hi : ℵ₀ ≤ θ) (lt : θ < ρ) : Nonempty (Layout ρ θ) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (address_count hi lt)
  let down (d : X) (b : J) : X := (d.1,d.2.1,b :: d.2.2)
  let up (d : X) : X := (d.1,d.2.1,d.2.2.tail)
  let write (b : J) (p : T × List A) : T × List A :=
    match b with
    | .inl a => (p.1,a :: p.2)
    | .inr u => (u.2,[])
  let read (d : X) := d.2.2.foldr write (d.2.1,[])
  refine ⟨⟨fun x t => e (x,t,[]),fun i b => e (down (e.symm i) b),
    fun i => e (up (e.symm i)),fun i => (e.symm i).2.2.length,
    fun i => (read (e.symm i)).1,fun i => (read (e.symm i)).2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x t
    rw [e.symm_apply_apply]
    rfl
  · intro x t y u eq
    have h := Prod.mk.inj (e.injective eq)
    exact ⟨h.1,(Prod.mk.inj h.2).1⟩
  · intro i a b eq
    have h := (Prod.mk.inj (Prod.mk.inj (e.injective eq)).2).2
    exact (List.cons.inj h).1
  · intro i b
    rw [e.symm_apply_apply]
    exact e.apply_symm_apply i
  · intro i b eq
    have h := congrArg (fun v => (e.symm v).2.2.length) eq
    rw [e.symm_apply_apply] at h
    exact Nat.succ_ne_self _ h
  · intro i ne
    rw [e.symm_apply_apply]
    suffices ∀ d : X, up d ≠ d → (up d).2.2.length < d.2.2.length from
      this (e.symm i) (fun eq => ne ((congrArg e eq).trans (e.apply_symm_apply i)))
    rintro ⟨x,t,_|⟨a,w⟩⟩ hn
    · exact (hn rfl).elim
    exact Nat.lt_succ_self w.length
  · intro x t
    rw [e.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · intro i a
    rw [e.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · intro i v t
    rw [e.symm_apply_apply]
    exact ⟨rfl,rfl⟩

#check layout_exists
#print axioms address_count
#print axioms layout_exists
end Wood
end MixedBV
end
