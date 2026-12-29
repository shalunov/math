import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Fintype.Pi

/-! The actual binary boundary, its cylinder basis, and scatteredness. -/
noncomputable section
namespace G53
open Set
abbrev Ray := ℕ → Bool
abbrev Node := List Bool

def pref (r : Ray) (n : ℕ) := List.ofFn (fun i : Fin n => r i.val)
@[simp] theorem pref_len (r : Ray) (n : ℕ) : (pref r n).length = n := List.length_ofFn
@[simp] theorem pref_get (r : Ray) {n i : ℕ} (h : i < (pref r n).length) :
    (pref r n)[i] = r i := List.getElem_ofFn h

theorem finite_level (n : ℕ) : {v : Node | v.length = n}.Finite := by
  refine (finite_range (fun f : Fin n → Bool => List.ofFn f)).subset ?_
  intro v h
  change v.length = n at h
  subst n
  exact ⟨v.get,List.ofFn_get v⟩

theorem pref_iff (r s : Ray) (n : ℕ) :
    pref r n = pref s n ↔ ∀ i < n, r i = s i := by
  constructor
  · intro e i hi
    have a : i < (pref r n).length := by simpa
    have b : i < (pref s n).length := by simpa
    rw [← pref_get r a,← pref_get s b]
    simp only [e]
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simpa using h i (by simpa using hi)

theorem pref_prefix (r : Ray) {i n : ℕ} (h : i ≤ n) : pref r i <+: pref r n := by
  rw [List.prefix_iff_eq_take,pref_len]
  apply List.ext_getElem (by simp [Nat.min_eq_left h])
  intro j _ _
  rw [List.getElem_take,pref_get,pref_get]

theorem ray_ext {r s : Ray} (h : ∀ n, pref r n = pref s n) : r = s := by
  funext i
  exact (pref_iff _ _ _).mp (h (i+1)) i (Nat.lt_succ_self _)

def Scattered (P : Set Ray) :=
  ∀ S : Set Ray, S ⊆ P → S.Nonempty →
    ∃ y ∈ S, ∃ U : Set Ray, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ S, z ∈ U → y = z

theorem cylinder_basis (x : Ray) (U : Set Ray) (hx : x ∈ U) (hu : IsOpen U) :
    ∃ n, ∀ y : Ray, pref x n = pref y n → y ∈ U := by
  obtain ⟨V,⟨z,n,rfl⟩,hz,h⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hu
  rw [← PiNat.mem_cylinder_iff_eq.mp hz] at h
  exact ⟨n,fun y e => h (PiNat.mem_cylinder_iff.mpr ((pref_iff y x n).mp e.symm))⟩

theorem pref_open (x : Ray) (n : ℕ) : IsOpen {y | pref x n = pref y n} := by
  convert PiNat.isOpen_cylinder (fun _ => Bool) x n using 1
  ext y
  exact eq_comm.trans ((pref_iff y x n).trans PiNat.mem_cylinder_iff.symm)

theorem countable_scattered {P D : Set Ray} (sub : P ⊆ D) (closed : IsClosed D)
    (count : D.Countable) : Scattered P := by
  intro S inc ne
  by_contra bad
  have pre : Preperfect S := by
    rw [preperfect_iff_nhds]
    intro x hx U hu
    obtain ⟨V,v,hv,xv⟩ := mem_nhds_iff.mp hu
    by_contra n
    exact bad ⟨x,hx,V,hv,xv,fun z hz zv => by
      by_contra e
      exact n ⟨z,⟨v zv,hz⟩,Ne.symm e⟩⟩
  let _ : MetricSpace Ray := PiNat.metricSpace (E:=fun _ => Bool)
  let := PiNat.completeSpace (E:=fun _ => Bool)
  obtain ⟨f,im,_,inj⟩ := (preperfect_iff_perfect_closure.mp pre).exists_nat_bool_injection
    (ne.mono subset_closure)
  have fm : ∀ r, f r ∈ D := fun r => closure_minimal (inc.trans sub) closed (im (mem_range_self r))
  let := count.to_subtype
  let _ : Countable (ℕ → Bool) := Function.Injective.countable
    (f := fun r => (⟨f r,fm r⟩ : D)) (fun _ _ e => inj (congrArg Subtype.val e))
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,e⟩ := hg (fun k => !(g k k))
  have t := congrFun e n
  change g n n = !(g n n) at t
  cases q : g n n <;> simp [q] at t
end G53
