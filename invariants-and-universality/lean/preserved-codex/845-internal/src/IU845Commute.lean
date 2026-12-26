import IU845Column
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C coin z o Y q U τ f y N : M}

theorem counted_fibre_null (Z : ZF M) (s : Scope w C coin z o Y q)
    (test : Test w C coin z N)
    (g : Graph f (fun t => t ∈ₘ C ∧ At q t y) (fun i => i ∈ₘ w))
    (inj : InjectiveGraph f) :
    ∃ A, At coin A z ∧ ∀ r, r ∈ₘ A ↔ r ∈ₘ C ∧ Hits C q N r y := by
  let P (i r : M) := r ∈ₘ C ∧ ∃ t, At f t i ∧ At N r t
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P
    by_formula
  have ex : ∀ i, i ∈ₘ w → ∃ A, At coin A z ∧ ∀ r, r ∈ₘ A ↔ P i r := by
    intro i _
    by_cases h : ∃ t, At f t i
    · obtain ⟨t,ti⟩ := h
      obtain ⟨A,a,e⟩ := testColumn Z s test (g.pair ti).1.1
      refine ⟨A,a,?_⟩
      intro r
      rw [e r]
      exact and_congr_right fun _ => ⟨fun rt => ⟨t,ti,rt⟩,
        fun ⟨b,bi,rb⟩ => inj b t i bi ti ▸ rb⟩
    · exact ⟨z,(scopeEmptyValue Z s).2,fun r => iff_of_false (s.2.2.2.1 r)
        fun ⟨_,t,ti,_⟩ => h ⟨t,ti⟩⟩
  obtain ⟨A,a,e⟩ := null_union Z s P d ex
  refine ⟨A,a,?_⟩
  intro r
  rw [e r]
  constructor
  · rintro ⟨_,_,rc,t,ti,rt⟩
    exact ⟨rc,t,(g.pair ti).1.1,rt,(g.pair ti).1.2⟩
  · rintro ⟨rc,t,tc,rt,ty⟩
    obtain ⟨i,ti⟩ := g.get ⟨tc,ty⟩
    exact ⟨i,(g.pair ti).2,rc,t,ti,rt⟩

theorem commutes_raw (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ)
    (comm : Commutes w C coin z Y U) : RawZero w C coin z Y q τ := by
  intro N hn
  obtain ⟨y,f,B,_,g,inj,_,b,cover⟩ := commutation_cover Z s hu ind comm N
  obtain ⟨A,a,e⟩ := counted_fibre_null Z s hn g inj
  obtain ⟨T,t,h⟩ := null_union_pair Z s b a
  exact ⟨T,(s.2.2.2.2.2.1.1.1.1.pair t).1,t,fun r rc bad =>
    (h r).mpr ((cover r rc bad).imp_right fun hit => (e r).mpr ⟨rc,hit⟩)⟩

/-- The stages that are proved here. This does not assert representation. -/
theorem internal_stages (M : Type u) [L.Structure M] (Z : ZF M)
    (w C coin z o Y q U : M) (s : Scope w C coin z o Y q) (hu : UF Y U) :
    Complete w Y U ∧ ∃ τ, Indicator z o Y U τ ∧ Probability w o Y τ (fun A => Sub A Y) ∧
      (ExpectedZero w C coin z o Y q τ ↔ RawZero w C coin z Y q τ) ∧
      (Commutes w C coin z Y U → ExpectedZero w C coin z o Y q τ) := by
  obtain ⟨c,τ,h,p,e⟩ := zero_one_law Z s hu
  exact ⟨c,τ,h,p,e,fun comm => e.mpr (commutes_raw Z s hu h comm)⟩
end IU845
