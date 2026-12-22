module
public import FiniteFibre14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Geo.VerticalPower14

def manyCut {J : Type} (W : Finset (List (Fin 2))) (s : J → W → Fin 3)
    (f : J → Space 2 → ℝ) (g : Space 2 → Space 2) :=
  {u : Space 2 | cube u ∧ ∀ j, u ∈ cut W (s j) (f j) g}

theorem Bank.many_format {I J : Type} [Fintype J] {b : Bool} (D : Bank b 2 2)
    {f : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ a, SliceGraph b (f a))
    (W : Finset (List (Fin 2))) (s : J → W → Fin 3) :
    Format b (fun (q : I ⊕ D.Param → ℝ) => manyCut W s (fun a => f a (q ∘ Sum.inl)) (D.eval (q ∘ Sum.inr))) := by
  let U := joint (parameters (I ⊕ D.Param)) (vars 2)
  have hz : V b U Prod.snd := fun i => .var (.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  exact (Form.all _ (fun (j : Fin 2) => (lt (c 0) (hz j)).conj (lt (hz j) (c 1)))).conj
    (Form.all _ (fun j : J => D.cut_format_b (hf j) W (s j)))

theorem many_box {J : Type} (W : Finset (List (Fin 2))) (s : J → W → Fin 3) (f : J → Space 2 → ℝ) (g : Space 2 → Space 2) :
    ∀ z ∈ manyCut W s f g, inBox z := fun z hz j => by
  simpa [abs_of_pos (hz.1 j).1] using (hz.1 j).2.le

theorem many_surj {J : Type} {W : Finset (List (Fin 2))} {f : J → Space 2 → ℝ} {base : Space 2 → Space 2}
    {u : Space 2} (hu : cube u) : ∃ y s, y ∈ manyCut W s f base ∧ twiceArg y = u := by
  let y : Space 2 := fun i => u i/2
  have he : twiceArg y = u := by funext i;unfold twiceArg y;ring
  have hy : cube y := by intro i;change 0 < u i/2 ∧ u i/2 < 1; constructor <;> linarith [(hu i).1,(hu i).2]
  refine ⟨y,fun j w => sgn3 (SurfaceSigns.mixed (f j ∘ base) w.val u),⟨hy,fun j => ⟨hy,?_⟩⟩,he⟩
  intro w;rw [he]

theorem many_banks {b : Bool} (u : Scalar b) {I J : Type} [Fintype I] [Fintype J] {maps : Set (Space 2 → Space 2)} (cat : Catalogue b maps)
    {f : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ a, SliceGraph b (f a))
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ M : Set (Space 2 → Space 2), Catalogue b M ∧ (∀ g ∈ M, Triangular g) ∧
    ∃ K B : ℕ, ∀ x g, g ∈ maps → ∀ s : J → W → Fin 3, BufferGuard M r K B (manyCut W s (fun a => f a x) g) := by
  classical
  obtain ⟨N,D,hD⟩ := cat
  let Labels := Fin N × (J → W → Fin 3)
  have get (j : Labels) : ∃ M : Set (Space 2 → Space 2), Catalogue b M ∧ (∀ g ∈ M, Triangular g) ∧
       ∃ K B : ℕ, ∀ (q : I ⊕ (D j.1).Param → ℝ),
       BufferGuard M r K B (manyCut W j.2 (fun a => f a (q ∘ Sum.inl)) ((D j.1).eval (q ∘ Sum.inr))) := by
    let _ := (D j.1).finite
    obtain ⟨M,hm,ht,K,B,H⟩ := planar_tri_buffer u ((D j.1).many_format hf W j.2) hr
    exact ⟨M,hm,ht,K,B,fun q => H q (many_box W j.2 _ _)⟩
  choose M hm ht num bound ok using get
  obtain ⟨K,hK⟩ := Finite.bddAbove_range num
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  refine ⟨{g|∃ j, g ∈ M j},finite_union M hm,fun g ⟨j,hj⟩ => ht j g hj,K,B,?_⟩
  intro x g hg s
  obtain ⟨i,v,ev⟩ := hD g hg
  let j : Labels := (i,s)
  let q : I ⊕ (D i).Param → ℝ := Sum.elim x v
  have H : BufferGuard (M j) r (num j) (bound j) (manyCut W s (fun a => f a x) g) := by
    rw [← ev];exact ok j q
  exact H.enlarge (fun _ hx => ⟨j,hx⟩) (hK (mem_range_self j)) (hB (mem_range_self j))

theorem many_stages {b : Bool} (u : Scalar b) {I J : Type} [Fintype I] [Fintype J] {F : (I → ℝ) → Set (Space 2)} (hF : Format b F)
    {f : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ a, SliceGraph b (f a))
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ M N : Set (Space 2 → Space 2), Catalogue b M ∧ Catalogue b N ∧
    ∃ K B L C : ℕ, ∀ x, (∀ v ∈ F x, inBox v) →
      ∃ base : Fin K → Space 2 → Space 2, ∃ g : Fin K → (J → W → Fin 3) → Fin L → Space 2 → Space 2,
        (∀ i j, JetBound r B (fun u => base i u j) ∧ JetBound r B (fun u => base i (twiceArg u) j)) ∧
        (∀ i s l j, JetBound r C (fun u => g i s l u j) ∧ JetBound r C (fun u => g i s l (twiceArg u) j)) ∧
        ∀ v ∈ F x, ∃ i s l, base i ∈ M ∧ g i s l ∈ N ∧ Triangular (base i ∘ (twiceArg ∘ g i s l)) ∧ SmoothTri (base i ∘ (twiceArg ∘ g i s l)) ∧ (∀ u, twice u → cube (g i s l u)) ∧
          (∀ u, twice u → base i (twiceArg (g i s l u)) ∈ F x) ∧
          (∃ u, cube u ∧ base i (twiceArg (g i s l u)) = v) ∧
          Triangular (base i) ∧ Triangular (g i s l) ∧ (∀ u, twice u → base i u ∈ F x) ∧
          ∀ u, twice u → g i s l u ∈ manyCut W s (fun a => f a x) (base i) := by
  classical
  obtain ⟨M,hM,tM,K,B,hbase⟩ := planar_tri_buffer u hF hr
  obtain ⟨N,hN,tN,L,C,hrecut⟩ := many_banks u hM hf W hr
  refine ⟨M,N,hM,hN,K,B,L,C,?_⟩
  intro x hbox
  obtain ⟨base,jet,hit⟩ := hbase x hbox
  have build (i : Fin K) (s : J → W → Fin 3) : ∃ g : Fin L → Space 2 → Space 2,
     (∀ l j, JetBound r C (fun u => g l u j) ∧ JetBound r C (fun u => g l (twiceArg u) j)) ∧
     (base i ∈ M → ∀ y ∈ manyCut W s (fun a => f a x) (base i), ∃ l, g l ∈ N ∧
      (∀ u, twice u → g l u ∈ manyCut W s (fun a => f a x) (base i)) ∧ ∃ u, cube u ∧ g l u = y) := by
    by_cases hi : base i ∈ M
    · obtain ⟨g,hg,hc⟩ := hrecut x (base i) hi s
      exact ⟨g,hg,fun _ => hc⟩
    have h0 : JetBound r C (fun _ : Space 2 => (0:ℝ)) := by
      refine ⟨by simp,fun _ _ => 0,?_,rfl,by simp⟩
      intro a ha p q hp hq t ht;simpa using hasDerivAt_const t (0:ℝ)
    exact ⟨fun _ _ _ => 0,fun _ _ => ⟨h0,h0⟩,fun h => False.elim (hi h)⟩
  choose g hjet hcover using build
  refine ⟨base,g,jet,hjet,?_⟩
  intro v hv
  obtain ⟨i,hi,dom,u,hu,ev⟩ := hit v hv
  obtain ⟨y,s,hy,ey⟩ := many_surj (W := W) (f := fun a => f a x) (base := base i) hu
  obtain ⟨l,hl,hin,t,ht,et⟩ := hcover i s hi y hy
  have hT := tri_comp (tM _ hi) (tri_comp twice_tri (tN _ hl))
  have hsmooth := smooth_rec (smooth_of_buffer (tM _ hi) hr (fun j => (jet i j).2))
    (smooth_of_buffer (tN _ hl) hr (fun j => (hjet i s l j).2)) hT (fun u hu => (hin u hu).1)
  refine ⟨i,s,l,hi,hl,hT,hsmooth,(fun u hu => (hin u hu).1),?_,⟨t,ht,by rw [et,ey,ev]⟩,?_⟩
  · intro z hz; apply dom; intro j
    have h := (hin z hz).1 j
    change 0 < 2*g i s l z j ∧ 2*g i s l z j < 2
    constructor <;> linarith [h.1,h.2]
  exact ⟨tM _ hi,tN _ hl,dom,hin⟩

end EAC.ResultI.Count.HP.Uniform.Trace14
end
