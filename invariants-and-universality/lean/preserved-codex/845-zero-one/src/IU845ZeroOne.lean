import IU845BaireLink
import IU845CompletedSwap

namespace IU845
universe u
variable {M : Type u} [L.Structure M]
variable {w C coin z o Y q U τ ρ K : M}

/-- Use an existing small-window certificate when present. Direct
interchange on the two completed powersets handles every other graph. -/
theorem error_sections (Z : ZF M) (s : Scope w C coin z o Y q)
    (p : Probability w o C ρ (Borel w C)) (rel : Relation C C K)
    (rows : ∀ r, r ∈ₘ C → Null w C ρ z (fun t => At K r t)) :
    Null w C ρ z (fun t => ¬Null w C coin z (fun r => At K r t)) := by
  by_cases ex : ∃ F, Cover w C z coin ρ K F
  · obtain ⟨F,cv⟩ := ex
    obtain ⟨D,E,_,kd,_,be,ez,ok⟩ := cv.completed_product Z s p.1 rel
    refine ⟨E,be,ez,?_⟩
    intro t tc bad
    by_contra te
    obtain ⟨A,ba,az,sub⟩ := ok t tc te
    refine bad ⟨A,ba,az,?_⟩
    rintro r rc ⟨u,uk,op⟩
    exact sub r rc ⟨u,kd u uk,op⟩
  exact Join.completedSwap M Z w C coin z o Y q ρ K s p rel rows

/-- The center is a set of the structure. The exceptional class family
depends on the entire relation. For each remaining class the exceptional
tapes are covered by one internal Borel set of fair value zero. -/
theorem centered_sections (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ) (rep : Represented w C o Y q τ)
    (H : M) :
    ∃ B, (∀ r, r ∈ₘ B ↔ r ∈ₘ C ∧ InRows Y U H r) ∧
      ∃ G, G ∈ₘ U ∧ ∀ y, y ∈ₘ G → Null w C coin z (fun r => ¬ (At H r y ↔ r ∈ₘ B)) := by
  obtain ⟨B,hb⟩ := Z.sep C (InRows Y U H) (by unfold InRows Row; by_formula)
  obtain ⟨ρ,rr,ro⟩ := rep
  obtain ⟨K,rel,link,rows⟩ := representative_error_rows Z s hu ind rr H
  have exc := error_sections Z s ⟨rr.1,ro⟩ rel rows
  obtain ⟨G,gu,good⟩ := descend_exception Z s hu ind rr link exc
  refine ⟨B,hb,G,gu,?_⟩
  intro y yg
  obtain ⟨A,ba,az,cov⟩ := good y yg
  refine ⟨A,ba,az,?_⟩
  intro r rc bad
  apply cov r rc
  rw [hb r,and_iff_right rc] at bad
  exact bad

theorem represented_commutes (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ) (rep : Represented w C o Y q τ) :
    Commutes w C coin z Y U := by
  intro H _
  obtain ⟨B,hb,G,gu,good⟩ := centered_sections Z s hu ind rep H
  refine ⟨G,gu,?_⟩
  intro y yg
  obtain ⟨A,ba,az,cov⟩ := good y yg
  refine ⟨A,ba,az,?_⟩
  intro r rc bad
  apply cov r rc
  rw [hb r,and_iff_right rc]
  exact bad

/-- The zero-score direction also supplies the actual normalized graph
and its internal disjoint-series law. -/
theorem expected_witness (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ) (prob : Probability w o Y τ (fun A => Sub A Y))
    (hit : ExpectedZero w C coin z o Y q τ) :
    ∃ f, Represents w C Y q f τ ∧ At f C o ∧ CountablyAdditive w C z f := by
  have raw := (zero_expected_iff_raw Z s ind).mp hit
  obtain ⟨σ,ρ,m,rs,ym,nz,_,dom⟩ := Join.receive M Z w C coin z o Y q τ s prob raw
  obtain ⟨f,g,⟨tot,_⟩,ratio,pre⟩ := normalized_preimages Z s hu ind rs ym nz dom
  obtain ⟨p,ca⟩ := normalized_countable M Z w C coin z o Y q ρ m f s rs.1 tot nz g ratio
  exact ⟨f,⟨p.1,prob.1,pre⟩,p.2,ca⟩

/-- Invariants and Universality, Corollary 8.4.5, The zero–one case. -/
theorem printed_internal_zero_one_8_4_5 (M : Type u) [L.Structure M] : ZeroOne845 M := by
  intro Z w C coin z o Y q U s hu
  have complete := complete_by_baire Z s hu
  obtain ⟨τ,ind⟩ := Z.indicator z o Y U
  have prob := indicator_probability Z s hu complete ind
  have forward := represented_commutes Z s hu ind
  refine ⟨complete,τ,ind,prob,⟨forward,commutation_suffices Z s hu ind⟩,?_,?_⟩
  · intro r
    exact (zero_expected_iff_raw Z s ind).mpr (commutes_raw Z s hu ind (forward r))
  intro hit
  obtain ⟨f,rep,unit,_⟩ := expected_witness Z s hu ind prob hit
  exact ⟨f,rep,unit⟩
end IU845
