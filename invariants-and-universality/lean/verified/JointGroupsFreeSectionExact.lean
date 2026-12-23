module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem freeQuotient_section {A I : Type u} [AddCommGroup A] (p : A →+ (I →₀ ℤ))
    (hp : Function.Surjective p) : ∃ s : (I →₀ ℤ) →+ A, ∀ y, p (s y) = y := by
  classical
  choose x hx using fun i : I => hp (Finsupp.single i 1)
  let s := Finsupp.liftAddHom (fun i => zmultiplesHom A (x i))
  have he : p.comp s = AddMonoidHom.id _ := by
    apply Finsupp.addHom_ext
    intro i k
    change p (s (Finsupp.single i k)) = Finsupp.single i k
    rw [show s (Finsupp.single i k) = k • x i from Finsupp.liftAddHom_apply_single _ _ _,
      map_zsmul,hx]
    change k • (Finsupp.singleAddHom i) (1 : ℤ) = Finsupp.single i k
    rw [← map_zsmul,zsmul_eq_mul,mul_one]
    rfl
  exact ⟨s,DFunLike.congr_fun he⟩

def splitAbelianQuotient {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (p : A →+ B) (s : B →+ A) (hs : ∀ y, p (s y) = y) : (p.ker × B) ≃+ A where
  toFun x := x.1.val + s x.2
  invFun a := (⟨a - s (p a),AddMonoidHom.mem_ker.mpr
    (by rw [map_sub,hs,sub_self])⟩,p a)
  left_inv := by
    rintro ⟨a,b⟩
    have hA : p a.val = 0 := AddMonoidHom.mem_ker.mp a.property
    have he : p (a.val + s b) = b := by rw [map_add,hA,hs,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change a.val + s b - s (p (a.val + s b)) = a.val
      rw [he,add_sub_cancel_right]
    · exact he
  right_inv := fun a => sub_add_cancel _ _
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change a.val + c.val + s (b+d) = (a.val+s b)+(c.val+s d)
    rw [map_add,add_add_add_comm]

#print axioms freeQuotient_section
#print axioms splitAbelianQuotient
end
end IU.Root.Ch17.JointGroups
