import FiniteClash1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {X k R : ZFSet.{u}} (B : Ground M l)

def Coding (M k R : ZFSet.{u}) (d : ZFSet.{u} → Prop) :=
  (∀ x ∈ M, d x → ∃ i ∈ M, i ∈ k ∧ pair x i ∈ R) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∀ i ∈ M, pair x i ∈ R → pair y i ∈ R → x = y)

def Width (M X k : ZFSet.{u}) := ∃ R ∈ M, Coding M k R (fun x => x ∈ X)

include B in
theorem Ground.finite_small (hx : X ∈ M) (h : (X : Set ZFSet.{u}).Finite) :
    Small M omega X := by
  have lift (S : Set ZFSet.{u}) (f : S.Finite) (sub : ∀ x ∈ S, x ∈ M) :
      ∃ D ∈ M, (D : Set ZFSet.{u}) = S ∧ Small M omega D := by
    induction S, f using Set.Finite.induction_on with
    | empty =>
      have z := B.transitive B.nat omega_zero
      exact ⟨_,z,coe_empty,is_blank omega_zero z⟩
    | @insert x S _ _ ih =>
      have m := sub x (Set.mem_insert _ _)
      obtain ⟨D,hm,e,k⟩ := ih (fun y a => sub y (Set.mem_insert_of_mem _ a))
      exact ⟨_,insert_in B.space m hm,by rw [coe_insert,e],
        small_insert B.space B.nat omega_closed m k⟩
  obtain ⟨D,_,e,k⟩ := lift _ h (fun _ a => B.transitive hx a)
  exact (show D = X from ZFSet.ext fun z => Set.ext_iff.mp e z) ▸ k

include B in
theorem Ground.coding (hk : k ∈ M) (h : Injects X k R) :
    Coding M k R (fun x => x ∈ X) := by
  refine ⟨?_,fun _ _ _ _ _ _ => h.2 _ _ _⟩
  intro x _ u
  obtain ⟨y,p,_⟩ := h.1.2 x u
  have v := (pair_mem_prod.mp (h.1.1 p)).2
  exact ⟨_,B.transitive hk v,v,p⟩

include B in
theorem Ground.width (hx : X ∈ M) (h : (X : Set ZFSet.{u}).Finite) :
    ∃ k ∈ omega, Width M X k := by
  obtain ⟨i,hi,F,hF,g⟩ := B.finite_small hx h
  exact ⟨i,hi,F,hF,B.coding (B.transitive B.nat hi) g⟩

include B in
theorem Ground.width_bound (hx : X ∈ M) (hk : k ∈ omega) (h : Width M X k) :
    (X : Set ZFSet.{u}).ncard ≤ (k : Set ZFSet.{u}).ncard := by
  classical
  obtain ⟨F,_,f,g⟩ := h
  let addr := fun x => if u : x ∈ X then (f x (B.transitive hx u) u).choose else ∅
  have atx (x) (u : x ∈ X) : addr x ∈ M ∧ addr x ∈ k ∧ pair x (addr x) ∈ F := by
    unfold addr
    rw [dite_eq_left u]
    exact (f x (B.transitive hx u) u).choose_spec
  apply Set.ncard_le_ncard_of_injOn addr (fun x a => (atx x a).2.1) _ (finite_member hk)
  intro x u y v e
  exact g _ (B.transitive hx u) _ (B.transitive hx v) _ (atx y v).1
    (e ▸ (atx x u).2.2) (atx y v).2.2

include B in
theorem Ground.decode_width (hx : X ∈ M) (hk : k ∈ M) (ord : OrdinalSet k)
    (h : Width M X k) : Below M X k := by
  obtain ⟨F,hF,p,q⟩ := h
  let D := relation k X (fun i x => pair x i ∈ F)
  have d : D ∈ M := B.rel hk hx (by internal_def)
  refine B.reverse hx hk d ?_ ?_ ord hk (B.below_sub hk hk (fun _ a => a))
  · intro x u
    obtain ⟨i,_,a,b⟩ := p _ (B.transitive hx u) u
    exact ⟨i,a,rel_mem.mpr ⟨a,u,b⟩⟩
  intro i x y u v
  obtain ⟨m,r,t⟩ := rel_mem.mp u
  obtain ⟨_,s,w⟩ := rel_mem.mp v
  exact q x (B.transitive hx r) y (B.transitive hx s) i (B.transitive hk m) t w

end IU1634.Internal
