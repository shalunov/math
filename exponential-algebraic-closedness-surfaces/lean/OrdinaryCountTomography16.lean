module
public import OrdinaryFibreMarks16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical Pointwise
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16
variable {n d e:ℕ}
def probe (a:Fin n→ℕ) (w:WeightCone n):ℝ:=wt (fun i=>(a i:ℤ)) w
theorem full_probe (X:Finset (WeightCone n)):∃a:Fin n→ℕ,Set.InjOn (probe a) X:=by
  let D:=(X-X).erase 0
  have nz (w:WeightCone n) (h:w∈D):w≠0:= (Finset.mem_erase.mp h).1
  obtain ⟨r,rp,free⟩:=positive_one D nz
  let a:=fun i=>(r i).toNat
  have ra:(fun i=>(a i:ℤ))=r:=funext fun i=>Int.toNat_of_nonneg (rp i).le
  refine ⟨a,fun u hu v hv equ=>?_⟩
  by_contra ne
  apply free (u-v) (Finset.mem_erase.mpr ⟨sub_ne_zero.mpr ne,Finset.sub_mem_sub hu hv⟩)
  rw [show wt r (u-v)=wt r u-wt r v by simp [wt,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib],sub_eq_zero]
  simpa only [probe,ra] using equ

theorem exact_count (u:Fin d→ℝ) (v:Fin e→ℝ) (eq:hinge u=hinge v) (s:ℝ):
    (Finset.univ.filter (fun i=>u i=s)).card=(Finset.univ.filter (fun i=>v i=s)).card:=by
  let Z:=((Finset.univ.image u)∪(Finset.univ.image v)).filter (·<s)
  obtain ⟨t,ts,below⟩:∃t:ℝ,t<s ∧ ∀z∈Z,z≤t:=by
    by_cases h:Z.Nonempty
    · exact ⟨Z.max' h,(Finset.mem_filter.mp (Z.max'_mem h)).2,fun a am=>Finset.le_max' _ _ am⟩
    exact ⟨s-1,by linarith,fun a am=>False.elim (h ⟨a,am⟩)⟩
  have cut {m:ℕ} (f:Fin m→ℝ) (cover:∀i,f i<s→f i∈Z):
      (Finset.univ.filter (fun i=>f i≤s)).card=(Finset.univ.filter (fun i=>f i≤t)).card+(Finset.univ.filter (fun i=>f i=s)).card:=by
    have p:(Finset.univ.filter (fun i=>f i≤s))=(Finset.univ.filter (fun i=>f i≤t))∪(Finset.univ.filter (fun i=>f i=s)):=by
      ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
      constructor
      · intro a;rcases lt_or_eq_of_le a with h|h;exact Or.inl (below _ (cover i h));exact Or.inr h
      rintro (h|h);exact h.trans ts.le;exact h.le
    rw [p,Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr;intro i h j
    exact ts.not_ge ((Finset.mem_filter.mp j).2 ▸ (Finset.mem_filter.mp h).2)
  have a:=cut u (fun i h=>Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),h⟩)
  have b:=cut v (fun i h=>Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),h⟩)
  have ca:=counted_roots _ _ eq s;have cb:=counted_roots _ _ eq t;omega

/-- Scalar Newton polygons determine the joint multiplicity at each vector
in a finite root bank; one positive integral probe separates both banks. -/
theorem vector_counts (u:Fin d→WeightCone n) (v:Fin e→WeightCone n)
    (eq:∀a:Fin n→ℕ,hinge (probe a ∘ u)=hinge (probe a ∘ v)) (w:WeightCone n):
    (Finset.univ.filter (fun i=>u i=w)).card=(Finset.univ.filter (fun i=>v i=w)).card:=by
  let X:=insert w ((Finset.univ.image u)∪(Finset.univ.image v))
  obtain ⟨a,inj⟩:=full_probe X
  have wx:w∈X:=Finset.mem_insert_self .. 
  have ux (i):u i∈X:=Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have vx (i):v i∈X:=Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  simpa only [Function.comp_apply,fun i=>(inj.eq_iff (ux i) wx),fun i=>(inj.eq_iff (vx i) wx)] using exact_count (probe a ∘ u) (probe a ∘ v) (eq a) (probe a w)
end EAC.ResultI.StrictCone.Newton16
end
