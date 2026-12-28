import OrdinaryWorlds1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {X A B Y Z D E n i b C : ZFSet.{u}} (U : Space M) (wm : omega ∈ M)
  (zm : Z ∈ M) (h : CylinderAlgebra M Y Z)

include U wm zm h in
theorem CylinderAlgebra.either (a : A ∈ Z) (b : B ∈ Z) : A ∪ B ∈ Z := by
  let S := relation omega Z (fun i t => (i = ∅ ∧ t = A) ∨ (i ≠ ∅ ∧ t = B))
  have w := (two (U.down zm a) (U.down zm b)).cons (U.down wm omega_zero)
  have v := (w.cons zm).cons wm
  have sm : S ∈ M := relation_mem U wm zm w (by space_def U v)
  have f : IsFunc omega Z S := by
    refine ⟨fun _ k => (mem_sep.mp k).1,?_⟩
    intro i r
    by_cases k : i = ∅
    · exact ⟨_,rel_mem.mpr ⟨r,a,.inl ⟨k,rfl⟩⟩,
        fun _ t => ((rel_mem.mp t).2.2.resolve_right fun e => e.1 k).2⟩
    exact ⟨_,rel_mem.mpr ⟨r,b,.inr ⟨k,rfl⟩⟩,
      fun _ t => ((rel_mem.mp t).2.2.resolve_left fun e => k e.1).2⟩
  suffices A ∪ B = countableJoin Y Z S from this.symm ▸ h.join _ sm f
  apply ZFSet.ext
  intro x
  rw [mem_union,countableJoin,mem_sep]
  constructor
  · rintro (u|u)
    · exact ⟨h.sets _ a u,_,omega_zero,_,a,rel_mem.mpr ⟨omega_zero,a,.inl ⟨rfl,rfl⟩⟩,u⟩
    have ne : number.{u} 1 ≠ ∅ := fun e => Nat.one_ne_zero (number_injective
      (show number.{u} 1 = number 0 from e))
    exact ⟨h.sets _ b u,_,number_mem 1,_,b,rel_mem.mpr ⟨number_mem 1,b,.inr ⟨ne,rfl⟩⟩,u⟩
  rintro ⟨_,_,_,_,_,m,u⟩
  rcases (rel_mem.mp m).2.2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inl u
  · exact .inr u

include U wm zm h in
theorem CylinderAlgebra.whole : prod Y Y ∈ Z ∧ ∅ ∈ Z := by
  have i := h.basic _ omega_zero true
  have s := h.sets _ i
  have v := h.either U wm zm i (h.compl _ i)
  have e : cylinderBit Y ∅ true ∪ squareCompl Y (cylinderBit Y ∅ true) = prod Y Y :=
    ZFSet.ext fun z => mem_union.trans (Iff.intro
      (fun j => j.elim (fun a => s a) (fun a => (mem_sep.mp a).1))
      (fun j => or_iff_not_imp_left.mpr fun k => mem_sep.mpr ⟨j,k⟩))
  have l : squareCompl Y (prod Y Y) = ∅ :=
    ZFSet.ext fun z => ⟨fun u => ((mem_sep.mp u).2 (mem_sep.mp u).1).elim,
      fun u => (notMem_empty z u).elim⟩
  rw [e] at v
  exact ⟨v,l ▸ h.compl _ v⟩

theorem square_ext (a : A ⊆ prod Y Y) (b : B ⊆ prod Y Y)
    (f : ∀ x ∈ Y, ∀ y ∈ Y, (pair x y ∈ A ↔ pair x y ∈ B)) : A = B := by
  apply ZFSet.ext
  intro z
  constructor
  · intro i
    obtain ⟨x,l,y,r,rfl⟩ := mem_prod.mp (a i)
    exact (f x l y r).mp i
  intro i
  obtain ⟨x,l,y,r,rfl⟩ := mem_prod.mp (b i)
  exact (f x l y r).mpr i

def BasicPatch (Y : ZFSet.{u}) (S : Set ZFSet.{u}) :=
  relation Y Y (fun x y => ∀ a ∈ S, Lit omega digits ∅ one x y a)

theorem atom_iff {x y} (n : i ∈ omega) (d : b ∈ digits) (s : Bool) :
    Lit omega digits ∅ one x y (tuple (if s then ∅ else one) i b) ↔
      (i ∈ (if s then x else y) ↔ b = one) := by
  cases s <;> simp [Lit,tuple,pair_inj,zero_ne_one,Ne.symm zero_ne_one,n,d]


theorem patch_sub {S : Set ZFSet.{u}} : BasicPatch Y S ⊆ prod Y Y := by
  intro x a
  unfold BasicPatch relation at a
  exact (mem_sep.mp a).1

include h in
theorem CylinderAlgebra.atom (m : i ∈ omega) (d : b ∈ digits) (s : Bool) :
    BasicPatch Y {tuple (if s then ∅ else one) i b} ∈ Z := by
  classical
  have j := h.basic i m s
  have e : BasicPatch Y {tuple (if s then ∅ else one) i b} =
      (if b = one then cylinderBit Y i s else squareCompl Y (cylinderBit Y i s)) := by
    by_cases a : b = one
    · rw [ite_eq_left a]
      apply square_ext patch_sub (h.sets _ j)
      intro x r y t
      rw [BasicPatch,rel_mem,cylinderBit,rel_mem]
      simp only [r,t,true_and,Set.forall_mem_singleton,atom_iff m d s]
      cases s <;> simp [a]
    rw [ite_eq_right a]
    apply square_ext patch_sub (h.sets _ (h.compl _ j))
    intro x r y t
    rw [square_compl r t,BasicPatch,rel_mem,cylinderBit,rel_mem]
    simp only [r,t,true_and,Set.forall_mem_singleton,atom_iff m d s]
    cases s <;> simp [a]
  rw [e]
  split
  · exact j
  exact h.compl _ j

include U wm zm h in
theorem CylinderAlgebra.patch (S : Set ZFSet.{u}) (f : S.Finite)
    (k : ∀ z ∈ S, z ∈ prod digits (prod omega digits)) : BasicPatch Y S ∈ Z := by
  induction S, f using Set.Finite.induction_on with
  | empty =>
    have e : BasicPatch Y ∅ = prod Y Y :=
      square_ext patch_sub (fun _ u => u) (by
        intro x a y b
        simp [BasicPatch,rel_mem,a,b])
    rw [e]
    exact (h.whole U wm zm).1
  | @insert a S _ _ ih =>
    have j := ih (fun _ u => k _ (Set.mem_insert_of_mem _ u))
    have l : BasicPatch Y {a} ∈ Z := by
      obtain ⟨t,r,v,g,rfl⟩ := mem_prod.mp (k a (Set.mem_insert _ _))
      obtain ⟨i,m,b,d,rfl⟩ := mem_prod.mp g
      rcases mem_pair.mp r with rfl|rfl
      · exact h.atom m d true
      exact h.atom m d false
    have b := h.either U wm zm (h.compl _ l) (h.compl _ j)
    have e : BasicPatch Y (insert a S) =
        squareCompl Y (squareCompl Y (BasicPatch Y {a}) ∪ squareCompl Y (BasicPatch Y S)) := by
      apply square_ext patch_sub (h.sets _ (h.compl _ b))
      intro x r y t
      rw [square_compl r t,mem_union,square_compl r t,square_compl r t]
      simp [BasicPatch,rel_mem,r,t]
    rw [e]
    exact h.compl _ b

end IU1634.Internal
