module
public import ParamImages
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP

variable {n p : ℕ}

/-- A family of semialgebraic sets of dimension at most p has a uniform
decomposition into sets with local Nash charts. -/
def NashCover (p : ℕ) (B : Set (Set (Space n))) :=
  ∃ (B' : Set (Set (Space n))) (k : ℕ), Family false B' ∧
    (∀ Z ∈ B', DimLE p Z ∧ Regular Z) ∧
    ∀ Y ∈ B, ∃ Z : Fin k → Set (Space n), (∀ i, Z i ∈ B' ∧ Z i ⊆ Y) ∧
      ∀ x ∈ Y, ∃ i, x ∈ Z i

def Lower (p : ℕ) (X : Set (Space n)) :=
  ∀ s : Fin p ↪ Fin n, interior ((fun x : Space n => x ∘ s) '' X) = ∅

theorem lower_zero {X : Set (Space n)} (h : Lower 0 X) : X = ∅ := by
  let s : Fin 0 ↪ Fin n := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he : (fun z : Space n => z ∘ s) '' X = univ :=
    eq_univ_of_forall fun _ => ⟨x,hx,Subsingleton.elim ..⟩
  specialize h s
  rw [he,interior_univ] at h
  exact Set.univ_nonempty.ne_empty h

def RelOpen (Y W : Set (Space n)) :=
  W ⊆ Y ∧ ∀ x ∈ W, W ∈ 𝓝[Y] x

/-- Uniform relative open cells and a lower-dimensional remainder.
Only real parameters occur, including in the two families being intersected. -/
def OpenCut (p : ℕ) (A B : Set (Set (Space n))) :=
  ∃ (C : Set (Set (Space n))) (l : ℕ), Family true C ∧ (∀ L ∈ C, Lower p L) ∧
    ∀ X ∈ A, ∀ Y ∈ B, ∃ L ∈ C, ∃ W : Fin l → Set (Space n),
      (∀ i, W i ⊆ X ∧ RelOpen Y (W i) ∧ IsPreconnected (W i)) ∧ L ⊆ X ∧
      ∀ x ∈ X ∩ Y, x ∈ L ∨ ∃ i, x ∈ W i

theorem regular_open {Y W : Set (Space n)} (hy : Regular Y) (ho : RelOpen Y W)
    (hw : IsPreconnected W) : Regular W := by
  refine ⟨hw,fun x hx => ?_⟩
  obtain ⟨k,U,r,hu,hr,ha,hm,a,he,rfl,hmap⟩ := hy.2 x (ho.1 hx)
  have he' : Tendsto r (𝓝 a) (𝓝[Y] (r a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(ha a he).continuousAt,mem_of_superset (hu.mem_nhds he) hm⟩
  have hv : U ∩ r ⁻¹' W ∈ 𝓝 a := inter_mem (hu.mem_nhds he) (he' (ho.2 _ hx))
  obtain ⟨V,hV,hVopen,haV⟩ := mem_nhds_iff.mp hv
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hVopen a haV
  let D := {z : Space k | ∀ i, a i - ε < z i ∧ z i < a i + ε}
  have hd : D = Metric.ball a ε := by
    ext z
    rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
    simp only [D,mem_ofPred_eq,Pi.sub_apply,Real.norm_eq_abs,abs_lt]
    exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  have hsub : D ⊆ U ∩ r ⁻¹' W := hd.symm ▸ hball.trans hV
  have heD : Form false (joint (vars k) (vars n)) (fun z => z.1 ∈ D) := by
    apply Form.all
    intro i
    have h : Expr false (joint (vars k) (vars n)) (fun z => (z.1 i : ℂ)) :=
      .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
    simpa using (Form.lt (.const (↑(a i-ε):ℂ)) h).conj (Form.lt h (.const (↑(a i+ε):ℂ)))
  refine ⟨k,D,r,hd.symm ▸ Metric.isOpen_ball,?_,ha.mono (hsub.trans inter_subset_left),
    fun _ hz => (hsub hz).2,a,hd.symm ▸ Metric.mem_ball_self hε,rfl,?_⟩
  · apply (heD.conj hr).congr
    exact fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hsub h.1).1,h.2⟩⟩
  · exact fun S hS => nhdsWithin_mono _ ho.1 (hmap S hS)

/-- A decomposition useful for induction, obtained without a counting
hypothesis on the lower-dimensional sets. -/
def Refinement (p : ℕ) (A B : Set (Set (Space n))) :=
  ∃ (C : Set (Set (Space n))) (k l : ℕ), Family true C ∧ (∀ L ∈ C, Lower p L) ∧
    ∀ X ∈ A, ∀ Y ∈ B, ∃ L : Fin k → Set (Space n), ∃ W : Fin k × Fin l → Set (Space n),
      (∀ i, W i ⊆ X ∧ Regular (W i)) ∧ (∀ i, L i ∈ C ∧ L i ⊆ X) ∧
      ∀ x ∈ X ∩ Y, (∃ i, x ∈ L i) ∨ ∃ i, x ∈ W i

theorem refine_family {A B : Set (Set (Space n))}
    (hb : NashCover p B)
    (hop : ∀ B', Family false B' → (∀ Z ∈ B', DimLE p Z ∧ Regular Z) → OpenCut p A B') :
    Refinement p A B := by
  classical
  obtain ⟨B',k,hf,hr,hB⟩ := hb
  obtain ⟨C,l,hC,hl,h⟩ := hop B' hf hr
  refine ⟨C,k,l,hC,hl,fun X hX Y hY => ?_⟩
  obtain ⟨Z,hZ,hcover⟩ := hB Y hY
  choose L hL W hw hm hc using fun i => h X hX (Z i) (hZ i).1
  refine ⟨L,fun i => W i.1 i.2,fun i => ⟨(hw _ _).1,regular_open (hr _ (hZ i.1).1).2
    (hw _ _).2.1 (hw _ _).2.2⟩,fun i => ⟨hL i,hm i⟩,?_⟩
  rintro x ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := hcover x hy
  rcases hc i x ⟨hx,hi⟩ with hh|⟨j,hj⟩
  · exact Or.inl ⟨i,hh⟩
  exact Or.inr ⟨(i,j),hj⟩

end EAC.ResultI.Count.HP
end
