module
public import Components8
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI.Count.HP.Local

variable {n p : ℕ} {A B : Set (Set (Space n))} {X Y : Set (Space n)}
    {I : Type} {F G : (I → ℝ) → Set (Space n)}

theorem paired (ha : Family true A) (hb : Family false B) :
    ∃ (I : Type) (_ : Fintype I) (F G : (I → ℝ) → Set (Space n)),
      Pf F ∧ Pf G ∧ ∀ X ∈ A, ∀ Y ∈ B, ∃ s, F s = X ∧ G s = Y := by
  obtain ⟨J,iJ,f,hf,ha⟩ := ha
  obtain ⟨K,iK,g,hg,hb⟩ := hb
  refine ⟨J ⊕ K,inferInstance,fun t => f (t ∘ Sum.inl),fun t => g (t ∘ Sum.inr),?_,?_,?_⟩
  · apply hf.subst_input id (fun z : ((J ⊕ K) → ℝ) × Space n => (z.1 ∘ Sum.inl,z.2))
    rintro _ (⟨_,⟨j,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
    · exact .var (Or.inl ⟨_,⟨.inl j,rfl⟩,rfl⟩)
    exact .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  · apply hg.subst_input (by simp) (fun z : ((J ⊕ K) → ℝ) × Space n => (z.1 ∘ Sum.inr,z.2))
    rintro _ (⟨_,⟨j,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
    · exact .var (Or.inl ⟨_,⟨.inr j,rfl⟩,rfl⟩)
    exact .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  intro X hx Y hy
  obtain ⟨s,rfl⟩ := ha X hx
  obtain ⟨t,rfl⟩ := hb Y hy
  exact ⟨Sum.elim s t,rfl,rfl⟩

def core (X Y : Set (Space n)) := {x | (x ∈ X ∧ x ∈ Y) ∧ X ∈ 𝓝[Y] x}
def fringe (X Y : Set (Space n)) := (X ∩ Y) ∩ (core X Y)ᶜ

theorem core_form (hf : Pf F) (hg : Pf G) : Pf (fun t => core (F t) (G t)) := by
  let U := joint (parameters I) (vars n)
  let Q := fun (a : (I → ℝ) × Space n) (r : ℝ) =>
    0 < r ∧ ∀ y, (box y a.2 r ∧ y ∈ G a.1) → y ∈ F a.1
  have h : Pred U (fun a => ∃ r, Q a r) := by
    apply exR Q
    have hr := read_tuple U 1 0
    refine (lt (lit 0) hr).conj ?_
    apply allV (fun (a : ((I → ℝ) × Space n) × Point 1) (y : Space n) =>
      (box y a.1.2 (readV a.2 0) ∧ y ∈ G a.1.1) → y ∈ F a.1.1)
    have hy := read_tuple (extra U 1) n
    have hx : Tuple U Prod.snd := fun i => .var (Or.inr ⟨_,⟨i,rfl⟩,rfl⟩)
    have hs (i : I) : Term U (fun z => z.1 i) := .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
    let s := fun z : (((I → ℝ) × Space n) × Point 1) × Point n => z.1.1.1
    have ht : ∀ i, Term (extra (extra U 1) n) (fun a => s a i) := fun i => wc (wc (hs i) 1) n
    exact impl ((box_form hy (wv (wv hx 1) n) (wc hr n)).conj (applyPf hg (s := s) ht hy))
      (applyPf hf (s := s) ht hy)
  apply ((Form.conj hf hg).conj h).congr
  intro z
  refine and_congr_right fun _ => ?_
  rw [Metric.mem_nhdsWithin_iff]
  exact ⟨fun ⟨r,hr,hs⟩ => ⟨r,hr,fun _ hy => hs _ ⟨(box_iff hr).mpr hy.1,hy.2⟩⟩,
    fun ⟨r,hr,hs⟩ => ⟨r,hr,fun _ hy => hs ⟨(box_iff hr).mp hy.1,hy.2⟩⟩⟩

theorem fringe_lower (u : Unary) (hx : Def X) (hy : Def Y) (hd : DimLE p Y) :
    Lower p (fringe X Y) := by
  classical
  let f := X.indicator (fun _ => (1:ℝ))
  have hf : Graph Y f := by
    intro α U z t hz ht
    have a := at_tuple hx hz
    apply ((at_tuple hy hz).conj (either (a.conj (eq (lit 1) ht)) (a.neg.conj (eq (lit 0) ht)))).congr
    intro i
    by_cases h : z i ∈ X <;> simp [f,h]
  have he : fringe X Y ⊆ failure Y f := by
    rintro x ⟨⟨ha,hb⟩,ho⟩
    refine ⟨hb,fun hc => ho ⟨⟨ha,hb⟩,?_⟩⟩
    have hh := hc.tendsto (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
      (show f x ≠ 0 by simp [f,ha]))
    change {y | f y ≠ 0} ∈ 𝓝[Y] x at hh
    apply mem_of_superset hh
    intro y h
    by_contra h'
    exact h (show f y = 0 from indicator_of_notMem h' _)
  intro s
  exact subset_empty_iff.mp ((interior_mono (image_mono he)).trans (failure_lower u hy hf hd s).le)

theorem core_open (X Y : Set (Space n)) : RelOpen Y (core X Y) := by
  refine ⟨fun _ h => h.1.2,?_⟩
  rintro x ⟨⟨_,_⟩,hx⟩
  have h : ∀ᶠ y in 𝓝[Y] x, ∀ᶠ z in 𝓝[Y] y, z ∈ X := eventually_eventually_nhdsWithin.mpr hx
  filter_upwards [hx,self_mem_nhdsWithin,h] with y ha hb he
  exact ⟨⟨ha,hb⟩,he⟩

end EAC.ResultI.Count.HP.Local
end
