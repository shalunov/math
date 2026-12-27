import IU885Suffix

/-! Uniform diffuseness, simultaneously over all cylinders from a
prescribed start, by the internal compactness theorem for nested tests. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ m n i j x y t : M}

theorem Heavy.restrict (h : RepresentativeLaw Q p W ρ) (u : Heavy ρ t m j x)
    (a : i ∈ₘ ωₘ) (s : Sub i j) : Heavy ρ t m i x := by
  obtain ⟨A,v,e,k,l⟩ := u
  obtain ⟨B,b⟩ := block_at m i x
  obtain ⟨w,r⟩ := h.law.1.get (b.borel a)
  exact ⟨B,w,b,r,h.law.mono (IU851.Join.host (model M)) (IU851.Join.sameOmega (model M))
    k r (b.shrink e s) t l⟩

theorem Heavy.change (u : Heavy ρ t m i x) (a : Agree i x y) : Heavy ρ t m i y := by
  obtain ⟨A,v,e,k,l⟩ := u
  exact ⟨A,v,e.move a,k,l⟩

theorem heavy_relation (ρ t m : M) : ∃ R, ∀ n x, edge R n x ↔
    n ∈ₘ ωₘ ∧ Tape x ∧ Heavy ρ t m n x := by
  obtain ⟨R,d⟩ := separation (prod ωₘ (power ωₘ))
    (fun z => ∃ n x, IsOP n x z ∧ Heavy ρ t m n x) (by iu884_formula)
  refine ⟨R,fun i x => ?_⟩
  rw [edge_iff,d,op_mem,power_spec]
  refine ⟨?_,fun e => ⟨⟨e.1,e.2.1⟩,_,_,op_spec.mpr rfl,e.2.2⟩⟩
  rintro ⟨⟨hi,hx⟩,_,_,a,e⟩
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp a)
  exact ⟨hi,hx,e⟩

theorem RepresentativeLaw.uniform_suffix (h : RepresentativeLaw Q p W ρ)
    (b : QuotientProjection Q p) (w : Nonprincipal Q W)
    (a : m ∈ₘ ωₘ) (k : PositiveTest t) :
    ∃ n, n ∈ₘ ωₘ ∧ m ∈ₘ n ∧ ∀ x, Tape x → ¬Heavy ρ t m n x := by
  obtain ⟨R,e⟩ := heavy_relation ρ t m
  have d : Decreases R := by
    intro i j x l _ s u
    have v := (e j x).mp u
    exact (e _ _).mpr ⟨l,v.2.1,Heavy.restrict h v.2.2 l s⟩
  by_contra q
  have ne (i : M) (hi : i ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge R i x := by
    by_contra z
    have no (n : M) (hn : n ∈ₘ ωₘ) (v : m ∈ₘ n) (s : Sub i n) : False :=
      q ⟨n,hn,v,fun x u j => z ⟨x,u,(e _ _).mpr ⟨hi,u,Heavy.restrict h j hi s⟩⟩⟩
    rcases nat_compare _ hi _ a with l|rfl|l
    · exact no _ (next_nat a) (successor_mem _) (fun j u =>
        (mem_succ _ _).mpr (.inl (nat_trans _ a _ l j u)))
    · exact no _ (next_nat a) (successor_mem _) (fun _ u => (mem_succ _ _).mpr (.inl u))
    · exact no _ hi l (sub_self _)
  obtain ⟨x,hx,r⟩ := cluster_point R d ne
  obtain ⟨n,hn,l⟩ := h.small_at b w hx a k
  obtain ⟨y,_,u,v⟩ := r n hn n hn
  exact l (((e _ _).mp u).2.2.change v.symm)

/-- The entire representative law from the Martin image, with tail
triviality and uniform smallness on every remote finite block partition. -/
theorem internal_diffuse_representation_8_8_5 (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D Q p μ : M, Degrees D ∧ Classes Q ∧ QuotientProjection Q p ∧
      IU845.Scope ωₘ (power ωₘ) μ ∅ₘ (IU851.Join.full (model M)) Q p ∧
      ∀ F W, MapOn F D Q → Ultra Q W → Nonprincipal Q W → MartinImage F Q W →
        ∃ ρ, RepresentativeLaw Q p W ρ ∧
          (∀ A v, InvariantEvent A → edge ρ A v → v = ∅ₘ ∨ v = IU851.Join.full (model M)) ∧
          ∀ m t, m ∈ₘ ωₘ → PositiveTest t →
            ∃ n, n ∈ₘ ωₘ ∧ m ∈ₘ n ∧ ∀ x, Tape x → ¬Heavy ρ t m n x := by
  obtain ⟨D,Q,p,μ,d,q,j,s,_,u⟩ := internal_representation_8_8_5 M ad
  refine ⟨D,Q,p,μ,d,q,j,s,fun F W g a w f => ?_⟩
  obtain ⟨_,_,ρ,h⟩ := u F W g a f
  exact ⟨ρ,h,fun _ _ => h.tail_trivial j,fun _ _ => h.uniform_suffix j w⟩
end InvariantsUniversality.Internal884.Q885
