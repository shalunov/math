import Maximize1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable (L : Rules c W N)
variable {F : Type} [AddCommGroup F] [DecidableEq F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}
open IU179.Packing

open scoped Classical

theorem partPrice {n : ℕ} (h : l ⊆ u₀.support) (deg : ∀ x ∈ l, L.deg x = n) :
    (∑ i ∈ l, squares (1 : AddGroupNorm F) (rate L) u₀ i) ^ ((4:ℝ)/2) =
      (l.card : ℝ)^2 / (n : ℝ)^2 := by
  have g (i) (hi : i ∈ l) : squares (1 : AddGroupNorm F) (rate L) u₀ i = (n:ℝ)⁻¹ := by
    rw [squares,IU179.Packing.coord,AddGroupNorm.apply_one,
      ite_eq_right (Finsupp.mem_support_iff.mp (h hi)),mul_one,rate,deg i hi,fee,
      ← Real.rpow_two,← Real.rpow_mul (Nat.cast_nonneg _),
      show -(1/2 : ℝ) * 2 = -1 by norm_num,Real.rpow_neg_one]
  rw [Finset.sum_congr rfl g,Finset.sum_const,nsmul_eq_mul,show (4:ℝ)/2 = 2 by norm_num,
    Real.rpow_two,mul_pow,inv_pow,div_eq_mul_inv]

theorem priced {f : Fin k → Finset (Site W)} (q : Plan L u₀ p f) :
    Trimmed L u₀ (Finset.univ.image f) ∧ score L u₀ (Finset.univ.image f) = cost p := by
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    obtain ⟨x,hx⟩ := q.used i
    exact Finset.disjoint_left.mp (q.apart i j ne) hx (h ▸ hx)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact q.legal i
  · intro t ht s hs ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    exact q.apart _ _ (fun h => ne (congrArg f h))
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨q.used i,q.active i⟩
  unfold score energy cost
  rw [Finset.sum_image inj.injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [partPrice L (q.active i) (q.degree i),q.width i]

theorem peakPlan (x : Site W →₀ F) :
    ∃ k, ∃ p : Fin k → ℕ × ℕ, ∃ f, Plan L x p f ∧ cost p = mass L x ^ (4 : ℕ) := by
  obtain ⟨s,⟨a,b⟩,h⟩ := maxScore L x
  let e := s.equivFin.symm
  let f (i : Fin s.card) := (e i).val
  have u (i) := (b _ (e i).property).1
  choose j hj using u
  let p (i) := (L.deg (j i),(f i).card)
  have q : Plan L x p f := by
    refine ⟨fun i => ⟨_,hj i⟩,fun i => (b _ (e i).property).2,fun i => a.1 _ (e i).property,fun _ => rfl,?_,?_⟩
    · intro i x hx
      obtain ⟨n,_,d,_,g,r⟩ := a.1 _ (e i).property
      exact tickEq ((L.arity _ _ g x (r x hx)).symm.trans (L.arity _ _ g _ (r _ (hj i))))
    intro i j ne
    exact a.2 (e i).property (e j).property (fun eq => ne (e.injective (Subtype.ext eq)))
  have eq : Finset.univ.image f = s := by
    ext t
    exact ⟨fun v => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp v; exact (e i).property,
      fun v => Finset.mem_image.mpr ⟨e.symm ⟨t,v⟩,Finset.mem_univ _,by simp [f]⟩⟩
  have z := (priced L q).2
  rw [eq] at z
  exact ⟨_,p,f,q,z.symm.trans h⟩

end IU1795.Ordinary.Fourth
end
