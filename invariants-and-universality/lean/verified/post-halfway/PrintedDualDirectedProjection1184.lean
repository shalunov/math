import PrintedBanachLatticePrincipalBands1185

noncomputable section
open Set
open scoped InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

def rkConeEvalSup (S : Set (StrongDual ℝ Z)) (x : Z) : ℝ :=
  sSup ((fun f=> f x) '' S)

omit [HasSolidNorm Z] in
theorem rkConeEvalSup_bdd (S : Set (StrongDual ℝ Z)) {v : StrongDual ℝ Z}
    (hB : v∈upperBounds S) {x : Z} (hx : 0≤x) :
    BddAbove ((fun f : StrongDual ℝ Z=>f x) '' S) := by
  refine ⟨v x,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (hB hf) hx

omit [HasSolidNorm Z] in
theorem rkConeEvalSup_upper (S : Set (StrongDual ℝ Z)) {v f : StrongDual ℝ Z}
    (hB : v∈upperBounds S) (hf : f∈S) {x : Z} (hx : 0≤x) :
    f x≤rkConeEvalSup S x :=
  le_csSup (rkConeEvalSup_bdd S hB hx) (mem_image_of_mem (fun f=>f x) hf)

omit [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z] in
theorem rkConeEvalSup_le (S : Set (StrongDual ℝ Z)) (hne : S.Nonempty)
    {x : Z} {t : ℝ} (h : ∀ f∈S,f x≤t) : rkConeEvalSup S x≤t := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

omit [HasSolidNorm Z] in
theorem rkConeEvalSup_add (S : Set (StrongDual ℝ Z)) (hne : S.Nonempty)
    (hd : DirectedOn (·≤·) S) {v : StrongDual ℝ Z} (hv : v∈upperBounds S)
    {x y : Z} (hx : 0≤x) (hy : 0≤y) :
    rkConeEvalSup S (x+y)=rkConeEvalSup S x+rkConeEvalSup S y := by
  apply le_antisymm
  · refine rkConeEvalSup_le S hne fun f hf=>?_ 
    rw [map_add]
    exact add_le_add (rkConeEvalSup_upper S hv hf hx) (rkConeEvalSup_upper S hv hf hy)
  · have H (f : StrongDual ℝ Z) (hf : f∈S) : rkConeEvalSup S y≤rkConeEvalSup S (x+y)-f x := by
      refine rkConeEvalSup_le S hne fun g hg=>?_
      obtain ⟨r,hr,hfr,hgr⟩ := hd f hf g hg
      have hr := rkConeEvalSup_upper S hv hr (add_nonneg hx hy)
      rw [map_add] at hr
      linarith only [hr,rkDual_le_iff.mp hfr hx,rkDual_le_iff.mp hgr hy]
    have U : rkConeEvalSup S x≤rkConeEvalSup S (x+y)-rkConeEvalSup S y := by
      apply rkConeEvalSup_le S hne
      intro f hf
      linarith only [H f hf]
    linarith only [U]

/-- On genuine positive continuous functionals, an order-bounded directed
supremum is the pointwise supremum on the original cone. -/
theorem rk_directed_sup_positiveDual (S : Set (StrongDual ℝ Z)) (hne : S.Nonempty)
    (hpos : ∀ f∈S,0≤f) (hd : DirectedOn (·≤·) S)
    {v : StrongDual ℝ Z} (hv : v∈upperBounds S) :
    ∃ p : StrongDual ℝ Z,0≤p ∧ IsLUB S p ∧ ∀ x≥0,p x=rkConeEvalSup S x := by
  obtain ⟨f,hf⟩ := hne
  have hne : S.Nonempty := ⟨f,hf⟩
  have h0 : rkConeEvalSup S 0=0 := by
    refine (rkConeEvalSup_le S hne (fun g _=>(map_zero g).le)).antisymm ?_
    simpa only [map_zero] using rkConeEvalSup_upper S hv hf (x:=0) le_rfl
  have h1 (a : Z) (ha : 0≤a) : 0≤rkConeEvalSup S a ∧ rkConeEvalSup S a≤‖v‖*‖a‖ := by
    refine ⟨(hpos f hf ha).trans (rkConeEvalSup_upper S hv hf ha),?_⟩
    refine (rkConeEvalSup_le S hne fun g hg=>hv hg ha).trans ?_
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ v.le_opNorm a)
  let ad : ∀ ⦃a b : Z⦄,0≤a→0≤b → rkConeEvalSup S (a+b)=rkConeEvalSup S a+rkConeEvalSup S b :=
    fun {a b : Z} ha hb=>rkConeEvalSup_add S hne hd hv (x:=a) (y:=b) ha hb
  let p := rkConeDual (rkConeEvalSup S) h0 ad ‖v‖ (fun {x} hx=>h1 x hx) (norm_nonneg v)
  have eval (x : Z) (hx : 0≤x) : p x=rkConeEvalSup S x := rkConeDual_apply _ _ _ _ _ _ hx
  refine ⟨p,?_,⟨?_,?_⟩,eval⟩
  · intro x hx
    exact ((h1 x hx).1).trans_eq (eval x hx).symm
  · intro q hq x hx
    rw [eval x hx]
    exact rkConeEvalSup_upper S hv hq hx
  · intro q hq x hx
    rw [eval x hx]
    exact rkConeEvalSup_le S hne fun g hg=>hq hg hx

theorem rk_directed_sup_disjoint (S : Set (StrongDual ℝ Z)) (hne : S.Nonempty)
    {a p : StrongDual ℝ Z} (ha : 0≤a) (hp : 0≤p)
    (hS : ∀ f∈S,0≤f ∧ a⊓f=0) (hL : IsLUB S p)
    (heval : ∀ x≥0,p x=rkConeEvalSup S x) :
    a⊓p=0 := by
  let t := a⊓p
  have ht : 0≤t := le_inf ha hp
  refine le_antisymm ?_ ht
  intro x hx
  have hval (f : StrongDual ℝ Z) (hf : f∈S) : f x≤p x-t x := by
    have h0 : t⊓f=0 := le_antisymm
      ((inf_le_inf_right _ inf_le_left).trans_eq (hS f hf).2) (le_inf ht (hS f hf).1)
    have hh : t+f=t⊔f := by
      have h := inf_add_sup t f
      simpa only [h0,zero_add] using h.symm
    have hl : t+f≤p := hh.trans_le (sup_le inf_le_right (hL.1 hf))
    have he := rkDual_le_iff.mp hl hx
    rw [add_apply] at he
    linarith only [he]
  have h := rkConeEvalSup_le S hne hval
  rw [← heval x hx] at h
  change t x≤0
  linarith only [h]

/-- Positive part of the actual projection onto the principal band of τ,
given by the explicit increasing lattice truncations. -/
theorem rk_principal_positive_projection_exists
    (τ v : StrongDual ℝ Z) (hτ : 0≤τ) (hv : 0≤v) :
    ∃ p : StrongDual ℝ Z,0≤p ∧ p≤v ∧ p∈rkPrincipalBand τ ∧ τ⊓(v-p)=0 ∧
      ∀ x≥0,p x = sSup (range fun n : ℕ=>(v⊓n • τ) x) := by
  let T (n : ℕ) := v⊓n • τ
  let S := range T
  have hM : Monotone T := fun i j h=>inf_le_inf_left _ (nsmul_le_nsmul_left hτ h)
  have pos (t : StrongDual ℝ Z) (ht : t∈S) : 0≤t := by
    obtain ⟨n,rfl⟩ := ht
    exact le_inf hv (nsmul_nonneg hτ _)
  have hB : v∈upperBounds S := by
    rintro _ ⟨n,rfl⟩
    exact inf_le_left
  have hD : DirectedOn (·≤·) S := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨T (max i j),mem_range_self _,hM (le_max_left _ _),hM (le_max_right _ _)⟩
  obtain ⟨p,hp,hL,heval⟩ := rk_directed_sup_positiveDual S (range_nonempty _) pos hD hB
  have hpv := hL.2 hB
  have hproj : p∈rkPrincipalBand τ := by
    intro f hf hd
    rw [abs_of_nonneg hp,inf_comm]
    refine rk_directed_sup_disjoint S (range_nonempty _) hf hp ?_ hL heval
    rintro _ ⟨n,rfl⟩
    exact ⟨pos (T n) (mem_range_self n),le_antisymm
      ((inf_le_inf_left _ inf_le_right).trans_eq (rk_predual_inf_nsmul_zero hf hτ
        (by simpa only [inf_comm] using hd) n)) (le_inf hf (pos (T n) (mem_range_self n)))⟩
  let a := τ⊓(v-p)
  have ha : 0≤a := le_inf hτ (sub_nonneg.mpr hpv)
  have tr (n : ℕ) : T n+a≤p := by
    apply le_trans _ (hL.1 (mem_range_self (n+1)))
    change T n+a≤v⊓((n+1) • τ)
    refine le_inf ((add_le_add (hL.1 (mem_range_self n)) inf_le_right).trans_eq (add_sub_cancel _ _)) ?_
    rw [succ_nsmul]
    exact add_le_add inf_le_right inf_le_left
  have hz : a=0 := by
    refine le_antisymm ?_ ha
    intro x hx
    have ht : rkConeEvalSup S x≤p x-a x := by
      refine rkConeEvalSup_le S (range_nonempty _) ?_
      rintro _ ⟨n,rfl⟩
      have H := rkDual_le_iff.mp (tr n) hx
      rw [add_apply] at H
      linarith only [H]
    rw [← heval x hx] at ht
    change a x≤0
    linarith only [ht]
  refine ⟨p,hp,hpv,hproj,hz,fun x hx=>?_⟩
  rw [heval x hx,rkConeEvalSup]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨T n,mem_range_self n,h⟩

#print axioms rk_principal_positive_projection_exists
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end
