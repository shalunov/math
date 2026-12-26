import IU1643DProfile

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

/-- A decoder and list interpretation using only the sets of W. -/
structure Decoded (W : V) (M : Set V) (q : V) : Prop where
  cardinals : Profile W M
  parametersIn : ∀ z ∈ parameters (actualAxes M) q, z ∈ W
  guests : ∃ T ∈ W, BMap (actualAxes M).input (actualAxes M).B T
  criterion : Universal W (rows M) (cols M) (colors M) ↔
    LargeB (some W) (rows M) (cols M) (πM M natOrder)
  criterionFormula : hostFormula.eval W (parameters (actualAxes M) q) ↔
    boundFormula.eval W [πM M natOrder,cols M,rows M]
  lists : Minimum (some W) (actualAxes M) q
  indexed : IndexedMinimum W (actualAxes M) q
  leastFormula : minimumFormula.eval W (parameters (actualAxes M) q)

variable {D : Book} {M : Set V} {G : Set P}

structure Negative (g : Ground D M G) : Prop where
  result : Decoded (world g) M (πM M groundQ)
  power : ∀ z : V, z ∈ πM M groundQ ↔ z ∈ world g ∧ z ⊆ colors M
  unbounded : ¬ LargeB (some (world g)) (rows M) (cols M) (πM M natOrder)
  impossible : ¬ Universal (world g) (rows M) (cols M) (colors M)
  noUnit : ¬ Minimum (some (world g)) (actualAxes M) unitQ
  falseIn : ¬ hostFormula.eval (world g) (parameters (actualAxes M) (πM M groundQ))

structure Positive (g : Ground D M G) : Prop where
  result : Decoded (extensionM g) M unitQ
  bounded : LargeB (some (extensionM g)) (rows M) (cols M) (πM M natOrder)
  possible : Universal (extensionM g) (rows M) (cols M) (colors M)
  trueIn : hostFormula.eval (extensionM g) (parameters (actualAxes M) unitQ)

theorem decode_truth (g : Ground D M G) (sub : groundData ⊆ M)
    {W q : V} (inW : world g ⊆ W) (hq : q ∈ W) (cp : Profile W M)
    (t : BMap (actualAxes M).input (actualAxes M).B (πM M test))
    (iff' : Single (some W) (actualAxes M) ↔ LargeB (some W) (rows M) (cols M) (πM M natOrder))
    (least' : Minimum (some W) (actualAxes M) q) : Decoded W M q := by
  simp only [groundData,Set.insert_subset_iff,Set.singleton_subset_iff] at sub
  obtain ⟨_,ht,hs,hi,hb,hc,hr⟩ := sub
  refine ⟨cp,?_,⟨_,inW (π_world g ht),t⟩,⟨fun u => iff'.mp (single_of_host u),
    fun b => host_of_single (iff'.mpr b)⟩,(host_eval ..).trans (iff'.trans (bound_eval ..).symm),
    least',(indexed_minimum ..).mpr least',(minimum_eval ..).mpr least'⟩
  intro z hz
  have e := param_map g groundQ
  simp only [parameters,List.map_cons,List.map_nil,List.cons.injEq] at e
  simp only [parameters,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hq
  · rw [← e.2.1]; exact inW (π_world g hs)
  · rw [← e.2.2.1]; exact inW (π_world g hi)
  · exact inW (π_world g hb)
  · exact inW (π_world g hc)
  · exact inW (π_world g hr)

theorem paired_truth (a : GCH) (g : Ground D M G) (sub : groundData ⊆ M)
    (chart : chartData ⊆ M) (d : Domains M) (pres : ExtensionCardinals g)
    (powers : ExtensionPowers g) (bounds : ExtensionBounds g)
    (no : ¬ Single none baseAxes) (low : ExactList κ₀ ℕ A (2 ^ κ₀))
    (yes : Universal (extensionM g) (rows M) (cols M) (colors M)) :
    Negative g ∧ Positive g := by
  obtain ⟨n,l,t⟩ := ground_truth g sub no low
  have incl := ground_in_extension g
  have p := cardinal_profile g d sub chart pres (W := world g) (fun _ h => h) incl (ground_cat g d a)
  have p' := cardinal_profile g d sub chart pres (W := extensionM g) incl (fun _ h => h) (extension_cat g powers)
  have q : groundQ ∈ M := sub (Or.inl rfl)
  have ht : test ∈ M := sub (Or.inr (Or.inl rfl))
  have b : baseAxes.B ∈ M := sub (by simp [groundData])
  have u := ground_not_large a g (sub (show baseAxes.R ∈ groundData by simp [groundData]))
    (sub (show baseAxes.C ∈ groundData by simp [groundData])) (chart (Or.inr (Or.inl rfl)))
  have v := extension_large g d bounds
  have y := single_of_host yes
  obtain ⟨one,w⟩ := unit_minimum g (actualAxes M) y (incl (π_world g ht)) t
  exact ⟨⟨decode_truth g sub (W := world g) (fun _ h => h) (π_world g q) p t
    (iff_of_false n u) l,power_truth g q b,u,fun r => n (single_of_host r),
    fun r => n (single_from_unit r),fun r => n ((host_eval ..).mp r)⟩,
    ⟨decode_truth g sub incl one p' t (iff_of_true y v) w,v,yes,(host_eval ..).mpr y⟩⟩

end
end InvariantsUniversality.FixedMoving.Decoder
