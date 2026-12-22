module
public import StrictClosedGenericCuts16
public import Advances
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.Tropical
variable {E F I:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite I]

/-- Retained incident cells cover the whole target by their true inward tangent cones,
even when the center is a corner. The selected cell may depend on the direction. -/
theorem tangent_covers (P:I→Cell E) (N:E→L[ℝ]F) (hd:PureDim (F:=F) P) (bal:Balanced P)
    (z:E) (hz:z∈retained P N) (u:F):
    ∃i,∃g:(P i).Good N,z∈(P i).carrier ∧
     ∀k,(P i).active z k→(P i).a k ((P i).back N (hd i) g u)≤0:=by
  classical
  obtain ⟨C,_,bd,_⟩:=optimal_bound P N hd
  choose y ys step bound using fun t:ℝ=>displacement P N hd bal bd hz (t•u)
  have ht:Tendsto y (𝓝[>] (0:ℝ)) (𝓝 z):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _=>dist_nonneg) (fun t=>show dist (y t) z ≤ C*‖t•u‖ from (dist_eq_norm (y t) z).symm ▸ bound t)
    have c:Continuous (fun t:ℝ=>C*‖t•u‖):=by fun_prop
    simpa using (c.continuousAt (x:=0)).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have fr:∃ᶠ t in 𝓝[>] (0:ℝ),∃i,(P i).Good N ∧ y t∈(P i).carrier:=
    (Eventually.of_forall ys).frequently
  obtain ⟨i,fi⟩:=Filter.frequently_exists.mp fr
  have g:=(fi.exists.choose_spec).1
  have my:=fi.mono fun _ e=>e.2
  have cz:z∈(P i).carrier:=by
    by_contra no
    exact my (ht.eventually ((P i).closed.isOpen_compl.mem_nhds no))
  obtain ⟨t,good,tp⟩:=(my.and_eventually self_mem_nhdsWithin).exists
  have pos:0<t:=tp
  have inn:y t-z∈(P i).S:=by
    convert (P i).S.sub_mem good.1 cz.1 using 1 <;> abel
  have eq:=((P i).back_forward N (hd i) g inn)
  rw [step,map_smul] at eq
  refine ⟨i,g,cz,fun k active=>?_⟩
  have le: (P i).a k (y t-z)≤0:=by
    have cl:=good.2 k
    rw [show y t-(P i).o=(y t-z)+(z-(P i).o) by abel,map_add,active] at cl
    linarith
  rw [←eq,map_smul,smul_eq_mul] at le
  exact nonpos_of_mul_nonpos_right le pos

/-- Restricting the image to ANY linear subspace still leaves ONE incident
retained cone with a full-dimensional relatively open patch of inward lifts.
No transversality of the subspace to fan walls is imposed. -/
theorem subspace_cone (P:I→Cell E) (N:E→L[ℝ]F) (hd:PureDim (F:=F) P) (bal:Balanced P)
    (z:E) (hz:z∈retained P N) (Q:Submodule ℝ F):
    ∃i,∃g:(P i).Good N,z∈(P i).carrier ∧ ∃O:Set Q, IsOpen O ∧ O.Nonempty ∧
      ∀u∈O,∀k,(P i).active z k→(P i).a k ((P i).back N (hd i) g u.val)≤0:=by
  classical
  let J:Type:={i:I//(P i).Good N ∧ z∈(P i).carrier}
  let C (j:J):Set Q:={u|∀k,(P j.val).active z k→(P j.val).a k ((P j.val).back N (hd j.val) j.property.1 u.val)≤0}
  have cl (j:J):IsClosed (C j):=by
    change IsClosed {u:Q | ∀ k, _}
    simp only [ofPred_forall]
    apply isClosed_iInter;intro k;apply isClosed_iInter;intro _
    apply isClosed_le _ continuous_const
    exact (P j.val).a k |>.continuous.comp (((P j.val).back N _ _).continuous.comp continuous_subtype_val)
  have full:⋃j,C j=univ:=by
    apply eq_univ_of_forall;intro q;rw [mem_iUnion]
    obtain ⟨i,g,zp,all⟩:=tangent_covers P N hd bal z hz q.val
    exact ⟨⟨i,g,zp⟩,all⟩
  obtain ⟨j,ne⟩:=nonempty_interior_of_iUnion_of_closed cl full
  exact ⟨j.val,j.property.1,j.property.2,interior (C j),isOpen_interior,ne,fun _ h=>interior_subset h⟩
end EAC.Tropical
end
