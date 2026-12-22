module
public import SmoothPatch14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns

theorem BufferGuard.enlarge {W V : Set (Space 2 → Space 2)} {X : Set (Space 2)} {r k b K B : ℕ}
    (h : BufferGuard W r k b X) (hW : W ⊆ V) (hk : k ≤ K) (hb : b ≤ B) :
    BufferGuard V r K B X := by
  classical
  obtain ⟨g,hg,hc⟩ := h
  let e : Fin k ↪ Fin K := Fin.castLEEmb hk
  let zero : Space 2 → Space 2 := fun _ _ => 0
  let f := Function.extend e g (fun _ => zero)
  have h0 : JetBound r B (fun _ : Space 2 => (0:ℝ)) := by
    refine ⟨by simp,fun _ _ => 0,?_,rfl,by simp⟩
    intro a ha x y hx hy t ht;simpa using hasDerivAt_const t (0:ℝ)
  refine ⟨f,?_,?_⟩
  · intro i j
    by_cases hi : ∃ l, e l = i
    · obtain ⟨l,rfl⟩ := hi
      simpa [f,e.injective.extend_apply] using And.intro ((hg l j).1.mono hb) ((hg l j).2.mono hb)
    simpa [f,Function.extend,hi,zero] using And.intro h0 h0
  intro z hz
  obtain ⟨i,hw,hin,t,ht,he⟩ := hc z hz
  refine ⟨e i,?_,?_,t,ht,?_⟩
  · simpa [f,e.injective.extend_apply] using hW hw
  · intro v hv;simpa [f,e.injective.extend_apply] using hin v hv
  simpa [f,e.injective.extend_apply] using he

/-- One finite bank for all recuts, independent of real inputs, all instances
of the first chart bank, and every possible derivative-sign assignment. -/
theorem recut_bank_b {b : Bool} (u : Scalar b) {I : Type} [Fintype I] {maps : Set (Space 2 → Space 2)} (cat : Catalogue b maps)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f)
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ M : Set (Space 2 → Space 2), Catalogue b M ∧ (∀ g ∈ M, Triangular g) ∧
    ∃ K B : ℕ, ∀ x g, g ∈ maps → ∀ s : W → Fin 3, BufferGuard M r K B (cut W s (f x) g) := by
  classical
  obtain ⟨N,D,hD⟩ := cat
  let J := Fin N × (W → Fin 3)
  have get (j : J) : ∃ M : Set (Space 2 → Space 2), Catalogue b M ∧ (∀ g ∈ M, Triangular g) ∧
       ∃ K B : ℕ, ∀ (q : I ⊕ (D j.1).Param → ℝ),
       BufferGuard M r K B (cut W j.2 (f (q ∘ Sum.inl)) ((D j.1).eval (q ∘ Sum.inr))) := by
    let _ := (D j.1).finite
    obtain ⟨M,hm,ht,K,B,H⟩ := planar_tri_buffer u ((D j.1).cut_format_b hf W j.2) hr
    exact ⟨M,hm,ht,K,B,fun q => H q (cut_box W j.2 _ _)⟩
  choose M hm ht num bound ok using get
  obtain ⟨K,hK⟩ := Finite.bddAbove_range num
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  refine ⟨{g|∃ j, g ∈ M j},finite_union M hm,fun g ⟨j,hj⟩ => ht j g hj,K,B,?_⟩
  intro x g hg s
  obtain ⟨i,v,ev⟩ := hD g hg
  let j : J := (i,s)
  let q : I ⊕ (D i).Param → ℝ := Sum.elim x v
  have H : BufferGuard (M j) r (num j) (bound j) (cut W s (f x) g) := by
    rw [← ev];exact ok j q
  exact H.enlarge (fun _ hx => ⟨j,hx⟩) (hK (mem_range_self j)) (hB (mem_range_self j))

theorem recut_bank {I : Type} [Fintype I] {maps : Set (Space 2 → Space 2)} (cat : Catalogue false maps)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false f)
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ M : Set (Space 2 → Space 2), Catalogue false M ∧ (∀ g ∈ M, Triangular g) ∧
    ∃ K B : ℕ, ∀ x g, g ∈ maps → ∀ s : W → Fin 3, BufferGuard M r K B (cut W s (f x) g) := recut_bank_b scalar_false cat hf W hr

theorem cut_surj {W : Finset (List (Fin 2))} {f : Space 2 → ℝ} {base : Space 2 → Space 2}
    {u : Space 2} (hu : cube u) : ∃ y s, y ∈ cut W s f base ∧ twiceArg y = u := by
  let y : Space 2 := fun i => u i/2
  have he : twiceArg y = u := by funext i;unfold twiceArg y;ring
  refine ⟨y,fun w => sgn3 (SurfaceSigns.mixed (f ∘ base) w.val u),⟨?_,?_⟩,he⟩
  · intro i;change 0 < u i/2 ∧ u i/2 < 1
    constructor <;> linarith [(hu i).1,(hu i).2]
  intro w;rw [he]

/-- Uniform actual sheet cover after the recut. Both original parametrizers
have their inner and doubled jets certified. The composite covers every point.
A true analytic and vertically k-monotone height is supplied on every fibre. -/
theorem raw_stages {b : Bool} (u : Scalar b) {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space 2)} (hF : Format b F)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f)
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ M N : Set (Space 2 → Space 2), Catalogue b M ∧ Catalogue b N ∧
    ∃ K B L C : ℕ, ∀ x, (∀ v ∈ F x, inBox v) →
      ∃ base : Fin K → Space 2 → Space 2, ∃ g : Fin K → (W → Fin 3) → Fin L → Space 2 → Space 2,
        (∀ i j, JetBound r B (fun u => base i u j) ∧ JetBound r B (fun u => base i (twiceArg u) j)) ∧
        (∀ i s l j, JetBound r C (fun u => g i s l u j) ∧ JetBound r C (fun u => g i s l (twiceArg u) j)) ∧
        ∀ v ∈ F x, ∃ i s l, base i ∈ M ∧ g i s l ∈ N ∧ Triangular (base i ∘ (twiceArg ∘ g i s l)) ∧ SmoothTri (base i ∘ (twiceArg ∘ g i s l)) ∧ (∀ u, twice u → cube (g i s l u)) ∧
          (∀ u, twice u → base i (twiceArg (g i s l u)) ∈ F x) ∧
          (∃ u, cube u ∧ base i (twiceArg (g i s l u)) = v) ∧
          Triangular (base i) ∧ Triangular (g i s l) ∧ (∀ u, twice u → base i u ∈ F x) ∧
          ∀ u, twice u → g i s l u ∈ cut W s (f x) (base i) := by
  classical
  obtain ⟨M,hM,tM,K,B,hbase⟩ := planar_tri_buffer u hF hr
  obtain ⟨N,hN,tN,L,C,hrecut⟩ := recut_bank_b u hM hf W hr
  refine ⟨M,N,hM,hN,K,B,L,C,?_⟩
  intro x hbox
  obtain ⟨base,jet,hit⟩ := hbase x hbox
  have build (i : Fin K) (s : W → Fin 3) : ∃ g : Fin L → Space 2 → Space 2,
     (∀ l j, JetBound r C (fun u => g l u j) ∧ JetBound r C (fun u => g l (twiceArg u) j)) ∧
     (base i ∈ M → ∀ y ∈ cut W s (f x) (base i), ∃ l, g l ∈ N ∧
      (∀ u, twice u → g l u ∈ cut W s (f x) (base i)) ∧ ∃ u, cube u ∧ g l u = y) := by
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
  obtain ⟨y,s,hy,ey⟩ := cut_surj (W := W) (f := f x) (base := base i) hu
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

theorem two_stage_b {b : Bool} (u : Scalar b) {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space 2)} (hF : Format b F)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f)
    (hlocal : ∀ x v, v ∈ F x → ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧
      f x =ᶠ[nhdsWithin v (F x)] h)
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ M N : Set (Space 2 → Space 2), Catalogue b M ∧ Catalogue b N ∧
    ∃ K B L C : ℕ, ∀ x, (∀ v ∈ F x, inBox v) →
      ∃ base : Fin K → Space 2 → Space 2, ∃ g : Fin K → (W → Fin 3) → Fin L → Space 2 → Space 2,
        (∀ i j, JetBound r B (fun u => base i u j) ∧ JetBound r B (fun u => base i (twiceArg u) j)) ∧
        (∀ i s l j, JetBound r C (fun u => g i s l u j) ∧ JetBound r C (fun u => g i s l (twiceArg u) j)) ∧
        ∀ v ∈ F x, ∃ i s l, base i ∈ M ∧ g i s l ∈ N ∧ Triangular (base i ∘ (twiceArg ∘ g i s l)) ∧ SmoothTri (base i ∘ (twiceArg ∘ g i s l)) ∧ (∀ u, twice u → cube (g i s l u)) ∧
          (∀ u, twice u → base i (twiceArg (g i s l u)) ∈ F x) ∧
          (∃ u, cube u ∧ base i (twiceArg (g i s l u)) = v) ∧
          ∀ a ∈ Ioo (0:ℝ) 2, ∀ k, List.replicate (k+1) 1 ∈ W →
          let H := fun t => f x (base i (twiceArg (g i s l ![a,t])))
          (∀ t ∈ Ioo (0:ℝ) 2, AnalyticAt ℝ H t) ∧
          (MonotoneOn (iteratedDeriv k H) (Ioo (0:ℝ) 2) ∨ AntitoneOn (iteratedDeriv k H) (Ioo (0:ℝ) 2)) := by
  obtain ⟨M,N,hM,hN,K,B,L,C,H⟩ := raw_stages u hF hf W hr
  refine ⟨M,N,hM,hN,K,B,L,C,?_⟩
  intro x hx
  obtain ⟨base,g,jb,jg,hit⟩ := H x hx
  refine ⟨base,g,jb,jg,?_⟩
  intro v hv
  obtain ⟨i,s,l,hi,hl,ht,hsm,cubeG,domG,ev,bt,gt,bd,gd⟩ := hit v hv
  exact ⟨i,s,l,hi,hl,ht,hsm,cubeG,domG,ev,fun a ha k hk => cut_fibre_mono bt gt bd (hlocal x) gd hk ha⟩
theorem two_stage {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space 2)} (hF : Format false F)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false f)
    (hlocal : ∀ x v, v ∈ F x → ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧
      f x =ᶠ[nhdsWithin v (F x)] h)
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ M N : Set (Space 2 → Space 2), Catalogue false M ∧ Catalogue false N ∧
    ∃ K B L C : ℕ, ∀ x, (∀ v ∈ F x, inBox v) →
      ∃ base : Fin K → Space 2 → Space 2, ∃ g : Fin K → (W → Fin 3) → Fin L → Space 2 → Space 2,
        (∀ i j, JetBound r B (fun u => base i u j) ∧ JetBound r B (fun u => base i (twiceArg u) j)) ∧
        (∀ i s l j, JetBound r C (fun u => g i s l u j) ∧ JetBound r C (fun u => g i s l (twiceArg u) j)) ∧
        ∀ v ∈ F x, ∃ i s l, base i ∈ M ∧ g i s l ∈ N ∧ Triangular (base i ∘ (twiceArg ∘ g i s l)) ∧ SmoothTri (base i ∘ (twiceArg ∘ g i s l)) ∧ (∀ u, twice u → cube (g i s l u)) ∧
          (∀ u, twice u → base i (twiceArg (g i s l u)) ∈ F x) ∧
          (∃ u, cube u ∧ base i (twiceArg (g i s l u)) = v) ∧
          ∀ a ∈ Ioo (0:ℝ) 2, ∀ k, List.replicate (k+1) 1 ∈ W →
          let H := fun t => f x (base i (twiceArg (g i s l ![a,t])))
          (∀ t ∈ Ioo (0:ℝ) 2, AnalyticAt ℝ H t) ∧
          (MonotoneOn (iteratedDeriv k H) (Ioo (0:ℝ) 2) ∨ AntitoneOn (iteratedDeriv k H) (Ioo (0:ℝ) 2)) := two_stage_b scalar_false hF hf hlocal W hr

end EAC.ResultI.Count.HP.Uniform.Trace14
end
