module
public import PfaffSigns14
public import ScalarBank14
public import Query12
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns
variable {S : Type}
/-- The algebraic witnesses are unrestricted and may alternate with negation.
All nonalgebraic calls have already been computed from the external
parameters and the single free real coordinate. -/
def ControlledRing (A : Params (S×ℝ)) := ∀f, A.test f →
  (∀x,Continuous (fun t : ℝ=>f (x,t))) ∧ ∃K,∀x,
    (∃t,f (x,t)≠0)→Size (fun t=>f (x,t)=0) K
def BoundaryFinite (P : S×ℝ→Prop) := ∃K:ℕ,∀x,∃s : Finset ℝ,s.card≤K ∧
  ∀t∉s,∀ᶠ y in 𝓝 t,P (x,y)↔P (x,t)
theorem sign_boundary {A : Params (S×ℝ)} (H : ControlledRing A)
    {P : S×ℝ→Prop} (h : Semi A P) : BoundaryFinite P := by
  classical
  induction h with
  | @pos f hf =>
    obtain ⟨cont,K,hh⟩ := H f hf
    refine ⟨K,fun x=>?_⟩
    by_cases n : ∃t,f (x,t)≠0
    · have fin : {t : ℝ|f (x,t)=0}.Finite := by
        by_contra inf
        obtain ⟨s,hs,eq⟩ := Set.Infinite.exists_subset_card_eq inf (K+1)
        have := hh x n s (fun t ht=>hs ht);omega
      refine ⟨fin.toFinset,hh x n _ (by simp),fun t ht=>?_⟩
      have ne : f (x,t)≠0 := by simpa using ht
      rcases lt_or_gt_of_ne ne with neg|pos
      · exact ((cont x).continuousAt.eventually_lt continuousAt_const neg).mono
          (fun y hy=>iff_of_false hy.not_gt neg.not_gt)
      exact (continuousAt_const.eventually_lt (cont x).continuousAt pos).mono (fun y hy=>iff_of_true hy pos)
    push Not at n
    exact ⟨∅,by simp,by simp [n]⟩
  | neg _ ih =>
    obtain ⟨K,H⟩ := ih
    refine ⟨K,fun x=>?_⟩
    obtain ⟨s,hs,h⟩ := H x
    exact ⟨s,hs,fun t ht=>(h t ht).mono fun y e=>not_congr e⟩
  | conj _ _ ih jh =>
    obtain ⟨K,H⟩ := ih;obtain ⟨L,J⟩ := jh
    refine ⟨K+L,fun x=>?_⟩
    obtain ⟨s,hs,h⟩ := H x;obtain ⟨v,hv,g⟩ := J x
    refine ⟨s∪v,(Finset.card_union_le ..).trans (Nat.add_le_add hs hv),fun t ht=>?_⟩
    simp only [Finset.mem_union,not_or] at ht
    filter_upwards [h t ht.1,g t ht.2] with y a b
    exact and_congr a b
theorem algebraic_projection {A : Params (S×ℝ)} (H : ControlledRing A)
    {U : Set (S×ℝ→ℂ)} (hU : Path.RealSigns.Inputs U A id) {P : S×ℝ→Prop}
    (h : Form false U P) : BoundaryFinite P :=
  sign_boundary H (eliminate (projection tarski_query) h A id hU)
theorem boundary_size {P : S×ℝ→Prop} (h : BoundaryFinite P) :
    ∃K,∀x,interior {t|P (x,t)}=∅ → Size (fun t=>P (x,t)) K := by
  classical
  obtain ⟨K,H⟩ := h
  refine ⟨K,fun x empty s hs=>?_⟩
  obtain ⟨v,hv,loc⟩ := H x
  apply (Finset.card_le_card (show s⊆v from ?_)).trans hv
  intro t ht
  by_contra e
  have hmem := mem_interior_iff_mem_nhds.mpr ((loc t e).mono fun y h=>h.mpr (hs t ht))
  exact (show t∉interior {t|P (x,t)} by rw [empty];simp) hmem

def scalarRing (S : Type) : Params (S×ℝ) where
  test f := ∃g : ScalarCode S, ∀x t,f (x,t)=g.run x t
  const a := ⟨.par (fun _=>a),fun _ _=>rfl⟩
  add := by rintro f g ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨.add a b,fun x t=>congrArg₂ (·+·) (ha x t) (hb x t)⟩
  mul := by rintro f g ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨.mul a b,fun x t=>congrArg₂ (·*·) (ha x t) (hb x t)⟩
theorem scalar_control (S : Type) : ControlledRing (scalarRing S) := by
  rintro f ⟨g,hg⟩
  obtain ⟨K,hK⟩ := g.uniform
  refine ⟨fun x=>?_,K,fun x=>?_⟩
  · simp_rw [hg];exact continuousOn_univ.mp (g.analytic x).continuousOn
  simp_rw [hg];exact hK x
theorem scalar_formula {P : S×ℝ→Prop} {U : Set (S×ℝ→ℂ)} (hu : Path.RealSigns.Inputs U (scalarRing S) id)
    (h : Form false U P) : ∃K,∀x,interior {t|P (x,t)}=∅ → Size (fun t=>P (x,t)) K :=
  boundary_size (algebraic_projection (scalar_control S) hu h)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
