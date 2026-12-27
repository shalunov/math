import SameExtension1795

/-! The ordinary omega has exactly the finite predecessor sets.
Successor and the recurrence on indices are expressible in V. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 

structure Clock (O : S.{u}) where
  tick : ℕ → S.{u}
  mem : ∀ n, tick n ∈ O
  enum : ∀ i ∈ O, ∃ n, i.Equiv (tick n)
  lt : ∀ i j, tick i ∈ tick j ↔ i < j

theorem clockOf (h : Minimum M V κ θ) : Nonempty (Clock (segment M ℵ₀)) := by
  obtain ⟨f,a,b,d⟩ := h.omega
  have ht : Ordinal.lift.{0} (Ordinal.type (α := Trace M N) (· < ·)) =
      Ordinal.lift.{u} (Ordinal.type (α := ℕ) (· < ·)) := by
    rw [h.standard,ord_eq_omega0.mpr rfl]
    simp [Ordinal.type_nat_lt]
  obtain ⟨e⟩ := Ordinal.lift_type_eq.{u,0,0}.mp ht
  refine ⟨fun n => f (e.symm n),fun n => (a _).mpr ⟨_,.refl _⟩,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := (a _).mp hi
    exact ⟨e j,by simpa using hj⟩
  intro i j
  change f (e.symm i) ∈ f (e.symm j) ↔ _
  rw [b]
  constructor
  · rintro ⟨k,hk,p⟩
    rw [← (d _ _).mp p] at hk
    exact e.symm.map_rel_iff.mp hk
  exact fun h' => ⟨_,e.symm.map_rel_iff.mpr h',.refl _⟩

def next (O i j : S.{u}) :=
  i ∈ j ∧ ∀ x ∈ O, x ∈ j → x ∈ i ∨ x.Equiv i

theorem nextD (o : O ∈ V) (hi : T c R i) (hj : T c R j) :
    D c R (fun w => next O (i w) (j w)) :=
  (hi.mem hj).and ((con c o).all (((var c).mem hj.wk).imp
    (((var c).mem hi.wk).or ((var c).eq hi.wk))))

namespace Clock
variable (N : Clock O)
theorem succ (n : ℕ) : next O (N.tick n) (N.tick (n+1)) := by
  refine ⟨(N.lt _ _).mpr (Nat.lt_succ_self _),fun x hx h => ?_⟩
  obtain ⟨j,e⟩ := N.enum x hx
  have hj := (N.lt _ _).mp ((PSet.Mem.congr_left e).mp h)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|h'
  · exact .inl ((PSet.Mem.congr_left e).mpr ((N.lt _ _).mpr h'))
  exact .inr (h' ▸ e)

theorem succEq {i j : S.{u}} {n : ℕ} (e : i.Equiv (N.tick n))
    (hj : j ∈ O) (h : next O i j) : j.Equiv (N.tick (n+1)) := by
  obtain ⟨k,g⟩ := N.enum j hj
  have hn := (N.lt _ _).mp ((PSet.Mem.congr_right g).mp ((PSet.Mem.congr_left e).mp h.1))
  have k' : k = n+1 := by
    by_contra hk
    have bad := h.2 _ (N.mem (n+1))
      ((PSet.Mem.congr_right g).mpr ((N.lt _ _).mpr (by omega)))
    rcases bad with b|b
    · have := (N.lt _ _).mp ((PSet.Mem.congr_right e).mp b)
      omega
    exact PSet.mem_irrefl _ ((PSet.Mem.congr_left (b.trans e)).mpr (N.succ n).1)
  exact k' ▸ g

end Clock

end IU1795.Ordinary
end
