module
public import TowerReciprocal14
@[expose] public section
noncomputable section
open Set Filter Topology Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

theorem local_no_interior {f : ℝ→ℝ} {I : Set ℝ} (ha : AnalyticOnNhd ℝ f I)
    (hc : IsPreconnected I) (hn : ∃t∈I,f t≠0) :
    interior {t | t∈I ∧ f t=0}=∅ := by
  by_contra h
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr h
  have mem : ∀ᶠ u in 𝓝 t,u∈I ∧ f u=0 := mem_interior_iff_mem_nhds.mp ht
  have e : f=ᶠ[𝓝 t] 0 := mem.mono fun _ hu=>hu.2
  obtain ⟨u,hu,ne⟩ := hn
  exact ne (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc (interior_subset ht).1 e hu)

theorem local_pole_rolle {I : Set ℝ} (cv : Convex ℝ I) {P : ℝ→Prop} {f g : ℝ→ℝ} (E : Finset ℝ)
    (hz : ∀x∈I,x∉E→(P x ↔ f x=0)) (hd : ∀x∈I,x∉E→HasDerivAt f (g x) x)
    {d : ℕ} (hi : Size (fun x => x∈I ∧ g x=0 ∧ x∉E) d) :
    Size (fun x=>x∈I ∧ P x) (2*E.card+d+1) := by
  classical
  have fin : {x | x∈I ∧ g x=0 ∧ x∉E}.Finite := by
    by_contra hn
    obtain ⟨s,hs,eq⟩ := Set.Infinite.exists_subset_card_eq hn (d+1)
    have := hi s (fun _ ht=>hs ht)
    omega
  let T := fin.toFinset
  have nt : T.card≤d := hi T fun x hx=>fin.mem_toFinset.mp hx
  have out : Size (fun x=>x∈I ∧ P x ∧ x∉E) (E.card+d+1) := by
    intro s hs
    apply (Finset.card_le_of_interleaved (t:=E∪T) ?_).trans
    · exact Nat.add_le_add_right ((Finset.card_union_le E T).trans (Nat.add_le_add_left nt E.card)) 1
    intro x hx y hy xy _
    by_cases hit : ∃z∈E,z∈Ioo x y
    · obtain ⟨z,hz,mem⟩:=hit;exact ⟨z,Finset.mem_union_left _ hz,mem⟩
    have isub : Icc x y ⊆ I := cv.ordConnected.out (hs x hx).1 (hs y hy).1
    have ok (z) (hm : z∈Icc x y) : z∉E := by
      rcases hm.1.eq_or_lt with rfl|xz
      · exact (hs x hx).2.2
      rcases hm.2.eq_or_lt with rfl|zy
      · exact (hs z hy).2.2
      exact fun hz=>hit ⟨z,hz,xz,zy⟩
    have cont : ContinuousOn f (Icc x y) := fun z hm => (hd z (isub hm) (ok z hm)).continuousAt.continuousWithinAt
    have eq := ((hz x (hs x hx).1 (hs x hx).2.2).mp (hs x hx).2.1).trans (((hz y (hs y hy).1 (hs y hy).2.2).mp (hs y hy).2.1).symm)
    obtain ⟨z,hm,e⟩ := exists_hasDerivAt_eq_zero xy cont eq (fun u hu=>hd u (isub (Ioo_subset_Icc_self hu)) (ok u (Ioo_subset_Icc_self hu)))
    exact ⟨z,Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨isub (Ioo_subset_Icc_self hm),e,ok z (Ioo_subset_Icc_self hm)⟩),hm⟩
  have ins : Size (fun x=>x∈E) E.card := fun s hs=>Finset.card_le_card hs
  have H : Size (fun x=>x∈I ∧ P x) (E.card+(E.card+d+1)) :=
    ins.combine out (fun x h=>by by_cases e:x∈E <;> simp [e,h.1,h.2])
  exact H.mono (by omega)

theorem local_pole_constant {I : Set ℝ} (io : IsOpen I) {P : ℝ→Prop} {f : ℝ→ℝ} (E : Finset ℝ)
    (he : interior {x|x∈I ∧ P x}=∅) (hz : ∀x∈I,x∉E→(P x↔f x=0))
    (hd : ∀x∈I,x∉E→HasDerivAt f 0 x) : Size (fun x=>x∈I ∧ P x) E.card := by
  intro s hs
  apply Finset.card_le_card
  intro x hx
  by_contra h
  obtain ⟨a,b,hm,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (io.mem_nhds (hs x hx).1) (E.finite_toSet.isClosed.isOpen_compl.mem_nhds (x:=x) h))
  have df : DifferentiableOn ℝ f (Ioo a b) := fun t ht => (hd t (sub ht).1 (sub ht).2).differentiableAt.differentiableWithinAt
  have dd : (Ioo a b).EqOn (deriv f) 0 := fun t ht => (hd t (sub ht).1 (sub ht).2).deriv
  have inc : Ioo a b ⊆ {t|t∈I ∧ P t} := fun t ht=>⟨(sub ht).1,(hz t (sub ht).1 (sub ht).2).mpr <|
    (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo df dd ht hm).trans ((hz x (hs x hx).1 h).mp (hs x hx).2)⟩
  have err := interior_maximal inc isOpen_Ioo hm
  rw [he] at err;exact err
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
