import CylinderJoins1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {Y x y A b i : ZFSet.{u}} (B : Ground M l)
open scoped Classical

def signAt (x : ZFSet.{u}) (i : ℕ) : ZFSet.{u} :=
  if number i ∈ x then one else ∅

theorem signAt_valid (x : ZFSet.{u}) (i : ℕ) :
    signAt x i ∈ digits ∧ (number i ∈ x ↔ signAt x i = one) := by
  unfold signAt
  split
  · rename_i a
    exact ⟨one_digit,iff_of_true a rfl⟩
  rename_i a
  exact ⟨zero_digit,iff_of_false a zero_ne_one⟩

theorem one_neighborhood (p : ↥Y) {S : Set ↥Y}
    (h : letI : TopologicalSpace ↥Y := realTop Y; S ∈ nhds p) :
    ∃ J : Set ℕ, J.Finite ∧ ∀ q : ↥Y, (∀ i ∈ J, number i ∈ q.val ↔ number i ∈ p.val) →
      q ∈ S := by
  let _ : TopologicalSpace ↥Y := realTop Y
  have u : S ∈ nhds p := h
  rw [nhds_induced (char Y)] at u
  obtain ⟨T,t,r⟩ := Filter.mem_comap.mp u
  rw [nhds_pi] at t
  obtain ⟨J,j,g,k,a⟩ := Filter.mem_pi.mp t
  refine ⟨J,j,fun q e => r (a ?_)⟩
  intro i hi
  have w : char Y q i = char Y p i := by simp only [char,e i hi]
  rw [w]
  exact mem_of_mem_nhds (k i)

include B in
theorem finite_patch {S : Set ZFSet.{u}} (s : S.Finite)
    (k : ∀ z ∈ S, z ∈ prod digits (prod omega digits)) :
    ∃ C ∈ cyls M, (C : Set ZFSet.{u}) = S := by
  have m := B.space.prod B.bits (B.space.prod B.nat B.bits)
  induction S, s using Set.Finite.induction_on with
  | empty =>
    have z := B.transitive B.nat omega_zero
    exact ⟨_,fin_mem.mpr ⟨null_sub _,z,is_blank omega_zero z⟩,coe_empty⟩
  | @insert z S _ t ih =>
    obtain ⟨C,hc,e⟩ := ih (fun _ i => k _ (Set.mem_insert_of_mem _ i))
    have u := k _ (Set.mem_insert _ _)
    have a := insert_in B.space (B.transitive m u) (fin_mem.mp hc).2.1
    have v : (↑(insert z C : ZFSet.{u}) : Set ZFSet.{u}) = insert z S := by rw [coe_insert,e]
    exact ⟨_,fin_mem.mpr ⟨coe_subset_coe.mp (by rw [v]; exact fun _ i => k _ i),
      a,B.finite_small a (by rw [v]; exact t.insert _)⟩,v⟩

include B in
theorem avoid_closed (h : ClosedSquare Y A) (p q : ↥Y) (u : pair p.val q.val ∉ A) :
    ∃ C ∈ cyls M, Hit omega digits ∅ one C p.val q.val ∧
      ∀ x ∈ Y, ∀ y ∈ Y, Hit omega digits ∅ one C x y → pair x y ∉ A := by
  let _ : TopologicalSpace ↥Y := realTop Y
  have e : {z : ↥Y × ↥Y | pair z.1.val z.2.val ∈ A}ᶜ ∈ nhds (p,q) :=
    h.isOpen_compl.mem_nhds u
  rw [nhds_prod_eq] at e
  obtain ⟨S,s,T,t,k⟩ := Filter.mem_prod_iff.mp e
  obtain ⟨J,j,f⟩ := one_neighborhood p s
  obtain ⟨K,r,g⟩ := one_neighborhood q t
  let atom := fun (l : Bool) (x : ZFSet.{u}) (i : ℕ) =>
    tuple (if l then ∅ else one) (number i) (signAt x i)
  have w (l x i) : atom l x i ∈ prod digits (prod omega digits) :=
    pair_mem_prod.mpr ⟨by cases l; exact one_digit; exact zero_digit,
      pair_mem_prod.mpr ⟨number_mem i,(signAt_valid x i).1⟩⟩
  obtain ⟨C,c,a⟩ := finite_patch B ((j.image (atom true p.val)).union (r.image (atom false q.val)))
    (by rintro _ (⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;> exact w _ _ _)
  have b (x y : ZFSet.{u}) (l : Bool) (i : ℕ) :
      Lit omega digits ∅ one x y (atom l (if l then p.val else q.val) i) ↔
        (number i ∈ (if l then x else y) ↔ number i ∈ (if l then p.val else q.val)) :=
    (atom_iff (number_mem i) (signAt_valid _ _).1 l).trans
      (iff_congr Iff.rfl (signAt_valid _ _).2.symm)
  refine ⟨C,c,?_,?_⟩
  · intro z i
    rcases (Set.ext_iff.mp a z).mp i with ⟨n,_,rfl⟩|⟨n,_,rfl⟩
    · exact (b _ _ true n).mpr Iff.rfl
    exact (b _ _ false n).mpr Iff.rfl
  intro x i y m v
  exact k (a := (⟨x,i⟩,⟨y,m⟩)) ⟨f _ (fun n z => (b x y true n).mp
    (v _ ((Set.ext_iff.mp a _).mpr (.inl ⟨n,z,rfl⟩)))),g _ (fun n z => (b x y false n).mp
      (v _ ((Set.ext_iff.mp a _).mpr (.inr ⟨n,z,rfl⟩))))⟩

end IU1634.Internal
