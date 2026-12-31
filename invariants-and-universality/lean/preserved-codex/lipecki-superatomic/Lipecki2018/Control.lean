import Lipecki2018.Mixture

/-! Transfer from the partial rows to all extensions by cutting at an atom of a quotient. -/
noncomputable section
open Set MeasureTheory
namespace Lipecki2018
variable {Ω : Type*} {M N R : Set (Set Ω)} {μ ν τ : Set Ω → ℝ} {C : Set Ω}

/-- Those cuts of the second algebra on which the extension is already controlled. -/
def good (N R : Set (Set Ω)) (ν τ : Set Ω → ℝ) : Set (Set Ω) :=
  {D | D ∈ N ∧ AC R (fun A => ν (D ∩ A)) τ}

theorem good_ideal (n : IsSetAlgebra N) (v : Charge (joinAlg M N) ν) (τ : Set Ω → ℝ) :
    IdealOn N (good N (joinAlg M N) ν τ) := by
  have r : IsSetAlgebra (joinAlg M N) := join_algebra
  refine ⟨fun _ i => i.1, ⟨n.empty_mem,?_⟩,?_,?_⟩
  · intro ε ep
    refine ⟨1,one_pos,fun A _ _ => ?_⟩
    simpa only [empty_inter, v.zero r] using ep
  · intro D E d e de
    refine ⟨d,?_⟩
    intro ε ep
    obtain ⟨δ,dp,b⟩ := e.2 ε ep
    exact ⟨δ,dp,fun A a ha =>
      (v.mono r (r.inter_mem (right_mem d) a) (r.inter_mem (right_mem e.1) a)
        (inter_subset_inter_left A de)).trans_lt (b A a ha)⟩
  · intro D E d e
    refine ⟨n.union_mem d.1 e.1,?_⟩
    intro ε ep
    obtain ⟨δ,dp,b⟩ := d.2 _ (half_pos ep)
    obtain ⟨η,hp,g⟩ := e.2 _ (half_pos ep)
    refine ⟨min δ η,lt_min dp hp,?_⟩
    intro A a ha
    change ν ((D ∪ E) ∩ A) < ε
    rw [union_inter_distrib_right]
    exact (v.subadd r (r.inter_mem (right_mem d.1) a) (r.inter_mem (right_mem e.1) a)).trans_lt
      ((add_lt_add (b A a (lt_min_iff.mp ha).1) (g A a (lt_min_iff.mp ha).2)).trans_eq
        (add_halves ε))

/-- A fixed neighbourhood captures the part over u up to a given uniform error.
The same D works for every event A of the join. -/
theorem approximate_slice (m : IsSetAlgebra M) (v : Extends M (joinAlg M N) μ ν)
    (c : C ∈ N) (u : StonePoint N) {ε : ℝ} (ep : 0 < ε) :
    ∃ D ∈ u.sets, ∀ A ∈ joinAlg M N, ν ((C ∩ D) ∩ A) ≤ row M μ u A + ε := by
  have r : IsSetAlgebra (joinAlg M N) := join_algebra
  let T := (fun D => ν (C ∩ D)) '' u.sets
  have tn : T.Nonempty := ⟨_,_,u.full,rfl⟩
  have tb : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨D,d,rfl⟩
    exact v.1.nonneg (r.inter_mem (right_mem c) (right_mem (u.sub d)))
  obtain ⟨_,⟨D,d,rfl⟩,hd⟩ := exists_lt_of_csInf_lt tn (lt_add_of_pos_right (sInf T) ep)
  have cd : C ∩ D ∈ joinAlg M N := r.inter_mem (right_mem c) (right_mem (u.sub d))
  refine ⟨D,d,?_⟩
  intro A a
  apply sub_le_iff_le_add.mp
  apply le_csInf (costs_nonempty m u A)
  rintro _ ⟨B,b,E,e,h,rfl⟩
  have ew : E ∈ joinAlg M N := right_mem (u.sub e)
  have l : sInf T ≤ ν ((C ∩ D) ∩ E) := by
    rw [inter_assoc]
    exact csInf_le tb ⟨_,u.inter d e,rfl⟩
  have gap : ν ((C ∩ D) \ E) < ε := by
    have sum := v.1.parts r cd ew
    change ν (C ∩ D) < sInf T + ε at hd
    linarith
  have cover : (C ∩ D) ∩ A ⊆ B ∪ ((C ∩ D) \ E) := by
    intro x hx
    by_cases xe : x ∈ E
    · exact .inl (h ⟨hx.2,xe⟩)
    · exact .inr ⟨hx.1,xe⟩
  have est := v.1.cover r (left_mem b) (r.sdiff_mem cd ew) (r.inter_mem cd a) cover
  rw [v.2 B b] at est
  exact sub_le_iff_le_add.mpr (est.trans (add_le_add_right gap.le _))

theorem control_all (m : IsSetAlgebra M) (n : IsSetAlgebra N) (s : Superatomic N)
    (v : Extends M (joinAlg M N) μ ν)
    (dom : ∀ u : StonePoint N, AC (joinAlg M N) (row M μ u) τ) :
    AC (joinAlg M N) ν τ := by
  have r : IsSetAlgebra (joinAlg M N) := join_algebra
  let I := good N (joinAlg M N) ν τ
  have i : IdealOn N I := good_ideal n v.1 τ
  by_cases h : univ ∈ I
  · simpa only [univ_inter] using h.2
  obtain ⟨C,c⟩ := s I i h
  let u := c.point n i
  exfalso
  apply c.nz
  refine ⟨c.mem,?_⟩
  intro ε ep
  have b := half_pos ep
  obtain ⟨D,d,hD⟩ := approximate_slice m v c.mem u (half_pos b)
  have off : C \ D ∈ I := d.2
  obtain ⟨δ,dp,p⟩ := off.2 _ b
  obtain ⟨η,hp,q⟩ := dom u _ (half_pos b)
  refine ⟨min δ η,lt_min dp hp,?_⟩
  intro A a ha
  have l := p A a (lt_min_iff.mp ha).1
  have g := q A a (lt_min_iff.mp ha).2
  have t := hD A a
  have cd := n.inter_mem c.mem (u.sub d)
  have k := n.sdiff_mem c.mem (u.sub d)
  have est := v.1.subadd r (r.inter_mem (right_mem cd) a) (r.inter_mem (right_mem k) a)
  rw [← union_inter_distrib_right, inter_union_sdiff] at est
  linarith

theorem simultaneous_ac (m : IsSetAlgebra M) (n : IsSetAlgebra N)
    (hc : N.Countable) (s : Superatomic N) (h : Charge M μ) :
    ∃ τ, Charge (joinAlg M N) τ ∧ ∀ ν, Extends M (joinAlg M N) μ ν → AC (joinAlg M N) ν τ := by
  obtain ⟨τ,t,d⟩ := control_rows m h (countable_points n hc s)
  exact ⟨τ,t,fun _ v => control_all m n s v d⟩

end Lipecki2018
