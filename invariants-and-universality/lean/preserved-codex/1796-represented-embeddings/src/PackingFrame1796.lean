import DenseWords1796

/-! Keep a fixed enumeration of real finite-support vectors across all
specializations of the face table. Arbitrary pointwise dense choices
would lose finite determination of the word tests. -/
noncomputable section
namespace IU1796.WordHost
open Cardinal IU179 FixedCardinal FixedCardinal.SectionHost IU1796.Selector
open UniformSpace UniformSpace.Completion
universe u
variable {X : Axis.{u}} (A : BitTable X) {p : ℝ}

theorem real_smul_norm {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : ℚ) (x : Y) :
    ‖(q : ℝ) • x‖ = ‖q‖ * ‖x‖ := by rw [norm_smul,Rat.norm_cast_real]

theorem table_norm (T : Tables.{u}) (hp : 2 < p) (f : Label.{u} → DenseVec T.Coord) :
    ∃ N : Seminorm ℚ Vec.{u}, midpoint p N ∧ ∀ x,
      N x = Packing.length T.allowed (normAddGroupNorm ℝ) T.scale p (comb f x) := by
  let _ := realNorm T.allowed T.single T.scale T.scale_pos p hp
  let _ := IU179.realSpace T.allowed T.single T.scale T.scale_pos p hp
  let N := Seminorm.of (𝕜 := ℚ) (fun x => ‖comb f x‖)
    (fun x y => by rw [map_add]; exact norm_add_le _ _)
    (fun q x => by rw [map_smul,rat_real]; exact real_smul_norm _ _)
  refine ⟨N,?_,fun _ => rfl⟩
  intro x y
  change ‖comb f ((1/2 : ℚ) • (x+y))‖ ^ p + ‖comb f ((1/2 : ℚ) • (x-y))‖ ^ p ≤
    (‖comb f x‖ ^ p + ‖comb f y‖ ^ p) / 2
  rw [map_smul,map_smul,map_add,map_sub,rat_real,rat_real,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,one_div]
  exact realClarkson T.allowed T.down T.single T.scale T.scale_pos p hp _ _

structure Fiber (T : Tables.{u}) (p : ℝ) (f : Label.{u} → DenseVec T.Coord)
    (l : T.Coord → Label.{u}) where
  E : Type u
  [g : NormedAddCommGroup E]
  [c : CompleteSpace E]
  v : Label.{u} → E
  dense : DenseRange v
  recs : Records T p (v ∘ l)
  numbers : ∀ w : Free.{u}, ‖Finsupp.liftAddHom (fun i => zmultiplesHom _ (v i)) w.toAdd‖ =
    Packing.length T.allowed (normAddGroupNorm ℝ) T.scale p (comb f (words w))
  real : ∃ _ : NormedSpace ℝ E, (∃ S : Set E, Dense S ∧ #S ≤ fixedTheta) ∧
    ClarksonHost.RealClarkson p E ∧ UniformConvexSpace E

theorem component (T : Tables.{u}) (hp : 2 < p) (card : #T.Coord ≤ fixedTheta)
    (f : Label.{u} → DenseVec T.Coord) (hf : Function.Surjective f)
    (l : T.Coord → Label.{u}) (hl : ∀ i, f (l i) = Finsupp.single i 1) :
    Nonempty (Fiber T p f l) := by
  let _ := realNorm T.allowed T.single T.scale T.scale_pos p hp
  let _ := IU179.realSpace T.allowed T.single T.scale T.scale_pos p hp
  let S := T.Coord →₀ ℝ
  have hc := clarksonCompletion hp
    (realClarkson T.allowed T.down T.single T.scale T.scale_pos p hp)
  let v (i) : Completion S := f i
  refine ⟨⟨Completion S,v,?_,?_,?_,inferInstance,
    densityFromSingles theta_uncountable.le card (toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap
      denseRange_coe,?_,clarksonUniformConvex hp hc⟩⟩
  · exact (denseRange_coe (α := S)).comp hf.denseRange (continuous_coe _)
  · have eq : v ∘ l = fun i => ((Finsupp.single i 1 : S) : Completion S) := by
      funext i
      simp only [Function.comp_apply,v,hl]
    rw [eq]
    exact (T.realRecords p hp).completion
  · intro w
    let V : Field.{u} := { E := fun _ => Completion S, v := fun _ => v }
    let z : Point.{u} := fun _ => false
    change ‖ev V z w.toAdd‖ = _
    rw [word_eval f V z (toCompl (α := S)) (fun _ => rfl)]
    exact Completion.norm_coe _
  · simpa only [ClarksonHost.RealClarkson,one_div] using hc

set_option maxHeartbeats 350000 in
theorem face_guest (h : GCH.{u}) (hp : 2 < p) (hx : ∀ m i, #(X m i) ≤ fixedTheta)
    (ne : ∀ m, Nonempty (∀ i, X m i)) :
    ∃ (V : Field.{u}) (l : Gen X → Label.{u}), BanachField p V ∧ Nonempty (Frame V p) ∧
      ∀ z, Records (sample A z) p (V.v z ∘ l) := by
  let _ : Nonempty (Gen X) := ⟨⟨(0,0),0,erase (ne 0).some 0⟩⟩
  have card : #(Gen X) ≤ fixedTheta :=
    (Tables.mk X (fun _ _ _ => false)).card theta_uncountable.le hx
  obtain ⟨f,hf⟩ := label_all card h
  choose l hl using fun i : Gen X => hf (Finsupp.single i 1)
  let Y (z : Point.{u}) := Classical.choice (component (sample A z) hp card f hf l hl)
  let V : Field.{u} := @Guest.mk _ (fun z => (Y z).E) (fun z => (Y z).g)
    (fun z => (Y z).c) (fun z => (Y z).v)
  choose N law read using fun z => table_norm (sample A z) hp f
  refine ⟨V,l,⟨fun z => (Y z).dense,fun z => (Y z).real⟩,
    ⟨⟨N,law,fun x => ?_,fun z w => (read z _).trans ((Y z).numbers w).symm⟩⟩,fun z => (Y z).recs⟩
  have eq (x) : (fun z => N z x) = length A p (comb f x) := funext fun z => read z x
  rw [eq]
  exact stable A hp _

end IU1796.WordHost
