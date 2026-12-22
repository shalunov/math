module
public import TropicalConjugates15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n:ℕ} {W V:Set (Point n)}

theorem trop_mono {U V:Set (Point n)} (sub:U⊆V) : Trop U⊆Trop V := by
  intro w hw m a ha c hc van
  exact hw m a ha c hc (fun p hp=>van p (sub hp))

private theorem unique_peak {w:Fin n→ℝ} (h:w∉Trop W) :
    ∃m,∃a:Fin m→Row n,∃c:Fin m→ℂ,∃b:Fin m, c b≠0 ∧
    (∀p∈W,∑i,c i*chi (a i) p.2=0) ∧ ∀i,i≠b→wt (a i) w<wt (a b) w := by
  simp only [Trop,mem_ofPred_eq] at h
  push Not at h
  obtain ⟨m,a,_,c,non,van,b,mx⟩:=h
  exact ⟨m,a,c,b,non b,van,mx⟩

private theorem chi_add' {y:Vec n} (hy:Torus y) (a b:Row n) :
    chi (a+b) y=chi a y*chi b y := by
  simp only [chi,Pi.add_apply,zpow_add₀ (hy _),Finset.prod_mul_distrib]

private theorem weight_add (a b:Row n) (w:Fin n→ℝ) : wt (a+b) w=wt a w+wt b w := by
  simp [wt,add_mul,Finset.sum_add_distrib]

theorem trop_union (hW:∀p∈W,Torus p.2) (hV:∀p∈V,Torus p.2) :
    Trop (W∪V)=Trop W∪Trop V := by
  classical
  apply Subset.antisymm _ (union_subset (trop_mono subset_union_left) (trop_mono subset_union_right))
  intro w hw
  by_contra h
  obtain ⟨m,a,c,b,cb,rel,peak⟩:=unique_peak (W:=W) (w:=w) (fun hh=>h (Or.inl hh))
  obtain ⟨k,a',c',b',cb',rel',peak'⟩:=unique_peak (W:=V) (w:=w) (fun hh=>h (Or.inr hh))
  let u (x:Fin m×Fin k):Row n:=a x.1+a' x.2
  let t (x:Fin m×Fin k):ℂ:=c x.1*c' x.2
  have comb (p:Point n) (hp:p∈W∪V) : ∑i,t i*chi (u i) p.2=0 := by
    have tor:Torus p.2:=hp.elim (hW p) (hV p)
    calc
      _ = (∑i,c i*chi (a i) p.2)*(∑j,c' j*chi (a' j) p.2) := by
        rw [Fintype.sum_prod_type,Finset.sum_mul]
        simp only [u,t,chi_add' tor,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring
      _ = 0 := hp.elim (fun pp=>by rw [rel p pp,zero_mul]) (fun pp=>by rw [rel' p pp,mul_zero])
  apply trop_not_peak hw u t comb (b,b') (mul_ne_zero cb cb')
  rintro ⟨i,j⟩ ne
  simp only [u,weight_add]
  by_cases ib:i=b
  · subst i
    exact add_lt_add_right (peak' j (fun eq=>ne (Prod.ext rfl eq))) _
  by_cases jb:j=b'
  · subst j; exact add_lt_add_left (peak i ib) _
  exact add_lt_add (peak i ib) (peak' j jb)

theorem trop_empty (n:ℕ) : Trop (∅ : Set (Point n))=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w h
  exact trop_not_peak h (fun _:Fin 1 => (0:Row n)) (fun _=>1) (by simp) 0 one_ne_zero
    (fun i hi=>False.elim (hi (Subsingleton.elim ..)))

theorem trop_finite_union {I:Type} (s:Finset I) (U:I→Set (Point n))
    (tor:∀ i∈s,∀p∈U i,Torus p.2) : Trop (⋃i∈s,U i)=⋃i∈s,Trop (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trop_empty]
  | @insert a s na ih =>
    simp only [Finset.mem_insert,Set.iUnion_iUnion_eq_or_left]
    rw [trop_union (tor _ (Finset.mem_insert_self ..)) (by
          intro p hp
          obtain ⟨i,hi,hp⟩:=mem_iUnion₂.mp hp
          exact tor i (Finset.mem_insert_of_mem hi) p hp),
        ih (fun i hi=>tor i (Finset.mem_insert_of_mem hi))]

/-- A geometrically split generic fibre may have several components. If
they are conjugates, its full tropicalization is nevertheless that of any
one of them; no absolute irreducibility is used. -/
theorem trop_conjugate_family {I:Type} [Fintype I] [Nonempty I] (Z:Set (Point n))
    (tor:∀p∈Z,Torus p.2) (σ:I→(ℂ≃+*ℂ)) :
    Trop (⋃i,conjugatePoint (σ i) '' Z)=Trop Z := by
  classical
  have h (i:I) : ∀p∈conjugatePoint (σ i) '' Z,Torus p.2 := by
    rintro _ ⟨q,qq,rfl⟩ j
    exact (σ i).injective.ne (tor q qq j) ∘ (fun e=>e.trans (map_zero _).symm)
  have eq:=trop_finite_union (s:=(Finset.univ:Finset I)) (fun i=>conjugatePoint (σ i) '' Z)
    (fun i _=>h i)
  simpa only [Finset.mem_univ,Set.iUnion_true,trop_conjugate,Set.iUnion_const] using eq

end EAC.ResultI.StrictCone
end
