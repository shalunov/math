import PID.Exhaust
import PID.Cyclic
import PID.Bounded

namespace PIDVariant
noncomputable section
universe u
open scoped Classical Cardinal DirectSum
variable {R : Type u} [CommRing R] {I J : Type u}

def sumSplit (d : I → R) (c : J → R) :
    CSum (Sum.elim d c) ≃ₗ[R] (CSum d × CSum c) := by
  let a := Sum.elim d c
  let l := cLift d (fun i => gen a (.inl i)) (show ∀ i, d i • gen a (.inl i) = 0 from fun i => gen_kill a (.inl i))
  let r := cLift c (fun i => gen a (.inr i)) (show ∀ i, c i • gen a (.inr i) = 0 from fun i => gen_kill a (.inr i))
  let y : I ⊕ J → CSum d × CSum c :=
    Sum.elim (fun i => (gen d i, 0)) (fun i => (0, gen c i))
  have hy (i) : a i • y i = 0 := by
    cases i <;> simp [a,y,Prod.smul_mk,gen_kill]
  let f := cLift a y hy
  let g := l.coprod r
  have hl : g.comp f = LinearMap.id := by
    apply cExt a
    rintro (i|i) <;> simp [f,g,l,r,y,LinearMap.coprod_apply]
  have h₁ : f.comp l = LinearMap.inl R _ _ := by
    apply cExt d
    intro i
    simp [f,l,y]
  have h₂ : f.comp r = LinearMap.inr R _ _ := by
    apply cExt c
    intro i
    simp [f,r,y]
  exact { f with
    invFun := g
    left_inv := DFunLike.congr_fun hl
    right_inv := fun (x,z) => by
      change f (l x + r z) = (x,z)
      rw [map_add,show f (l x) = (x,0) from DFunLike.congr_fun h₁ x,
        show f (r z) = (0,z) from DFunLike.congr_fun h₂ z]
      simp }

def freeEquiv (R I : Type u) [CommRing R] : (I →₀ R) ≃ₗ[R] CSum (fun _ : I => (0 : R)) :=
  let e : Cyc (0 : R) ≃ₗ[R] R := Submodule.quotEquivOfEqBot _ (by simp)
  (finsuppLequivDFinsupp R).trans (DFinsupp.mapRange.linearEquiv fun _ => e.symm)

structure Stages (R A : Type u) [CommRing R] [AddCommGroup A] [Module R A] where
  S : ℕ → Submodule R A
  mono : Monotone S
  covers : ∀ x, ∃ n, x ∈ S n
  I : ℕ → Type u
  d : ∀ n, I n → R
  proper : ∀ n i, ¬ IsUnit (d n i)
  eqv : ∀ n, S n ≃ₗ[R] CSum (d n)

theorem cyclic_stages (R A : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Countable R] [AddCommGroup A] [Module R A] : Nonempty (Stages R A) := by
  obtain ⟨_, F, ⟨e⟩, hc⟩ := free_lattice R A
  have h (n : ℕ) : ∃ (I : Type u) (d : I → R), (∀ i, ¬ IsUnit (d i)) ∧
      Nonempty (stage F n ≃ₗ[R] CSum d) := by
    obtain ⟨J, K, ⟨E⟩, hK⟩ := stage_split e n
    obtain ⟨I, d, hd, ⟨g⟩⟩ := bounded_decomposition (denominator_ne R n) hK
    refine ⟨I ⊕ J,Sum.elim d (fun _ => 0),?_,
      ⟨E.trans ((g.prodCongr (freeEquiv R J)).trans (sumSplit d (fun _ => 0)).symm)⟩⟩
    rintro (i | i)
    · exact (hd i).2
    · exact not_isUnit_zero
  choose I d hd hg using h
  exact ⟨⟨stage F, stage_mono F, hc, I, d, hd, fun n => (hg n).some⟩⟩

theorem Stages.index_size {A : Type u} [AddCommGroup A] [Module R A]
    (T : Stages R A) (n : ℕ) : #(T.I n) ≤ #A :=
  (Cardinal.mk_le_of_injective ((T.eqv n).symm.injective.comp
    (gen_inj (T.d n) (T.proper n)))).trans (Cardinal.mk_subtype_le _)

#print axioms bounded_decomposition
#print axioms cyclic_stages
#print axioms Stages.index_size
end
end PIDVariant
