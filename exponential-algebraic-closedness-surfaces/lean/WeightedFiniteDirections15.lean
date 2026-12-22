module
public import WeightedDefectiveAngles15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

def weightScale (w:Fin n→ℕ) (t:ℂ) (x:Vec n):Vec n:=fun i=>t^(w i)*x i

theorem finite_weight_chart {S:Set (Vec n)} (w:Fin n→ℕ) (pos:∀i,0<w i)
    (act:∀z∈S,∀t:ℂ,t≠0 → weightScale w t z∈S) (upper:¬AtLeast S id 2) (i:Fin n) :
    {z∈S|z i=1}.Finite := by
  have hc (j:Fin n):((fun z:Vec n=>z j) '' {z∈S|z i=1}).Finite:=by
    by_cases ij:i=j
    · subst j
      apply (Set.finite_singleton (1:ℂ)).subset
      rintro _ ⟨z,hz,rfl⟩;exact hz.2
    apply finite_weight_slopes (a:=w i) (b:=w j) (pos i)
    · intro z zs t tn;exact ⟨weightScale w t z,act z zs t tn,rfl,rfl⟩
    · intro dom
      let e:Fin 2→Fin n:=![i,j]
      have ei:Function.Injective e:=by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all [e,Ne.symm ij]
      apply upper
      refine ⟨⟨e,ei⟩,?_⟩
      have eq:(fun z:Vec n=>fun k:Fin 2=>z (e k))=(fun z=>![z i,z j]):=by
        funext z k;fin_cases k <;> rfl
      exact eq ▸ dom
  exact (Set.Finite.pi' hc).subset (fun z hz j=>⟨z,hz,rfl⟩)

/-- Rank ≤1 weighted cones have finitely many actual nonzero orbit
representatives, without passage to a weighted-projective orbifold. -/
theorem finite_weighted_directions {S:Set (Vec n)} (w:Fin n→ℕ) (pos:∀i,0<w i)
    (act:∀z∈S,∀t:ℂ,t≠0 → weightScale w t z∈S) (upper:¬AtLeast S id 2) :
    ∃T:Set (Vec n),T.Finite ∧ (∀z∈T,z∈S ∧ z≠0) ∧
      ∀x∈S,x≠0 → ∃z∈T,∃t:ℂ,t≠0 ∧ x=weightScale w t z := by
  classical
  let T:=⋃i,{z∈S|z i=1}
  refine ⟨T,Set.finite_iUnion (finite_weight_chart w pos act upper),?_,?_⟩
  · intro z hz
    obtain ⟨i,mem,one⟩:=Set.mem_iUnion.mp hz
    exact ⟨mem,fun e=>by simp [e] at one⟩
  intro x hx nz
  obtain ⟨i,hi⟩:∃i,x i≠0:=by by_contra! no;exact nz (funext no)
  obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (x i)⁻¹ (pos i)
  have un:u≠0:=by intro h;simp [h,(pos i).ne'] at hu;exact hi hu.symm
  refine ⟨weightScale w u x,Set.mem_iUnion.mpr ⟨i,act x hx u un,?_⟩,u⁻¹,inv_ne_zero un,?_⟩
  · change u^(w i)*x i=1; rw [hu,inv_mul_cancel₀ hi]
  · funext j; simp [weightScale,un,←mul_assoc]
end EAC.ResultI.Weighted15
end
