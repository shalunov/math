import FirstJump.Transfer.NameCuts

/-! The two actual scalar predicates agree for all tapes, including
terminating and eventually constant binary expansions. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal.Cubical RR.Internal.Rounding
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
variable {x y m : Real M} {a b : Fn M} {i j n p k r t s : N M}

/-- Reach every dyadic strictly below a binary prefix, without a
nontermination or randomness assumption on the binary tape. -/
theorem rounded_reaches (h : Minima.Internal.RationalName m a b) (d : k < rank m n) :
    ∃ s, stretch k s ≤ rounded a b (plus n s) := by
  obtain ⟨s,g⟩ := (h.2.2 n k).mpr ⟨n,stretch_lt n d⟩
  have q := cut_later (h.1 (plus n s)) (h.2.1 _ _ (leQ n s)) g
  refine ⟨s,le_rounded ?_ ?_⟩
  · rw [pow,stretch_assoc]
    exact stretch_mono _ (le_of_lt (IU823FO.trans d (rank_bound _ _)))
  rw [times_comm,times_scale,times_comm k,stretch_assoc (a _)]
  exact stretch_lt s q

theorem rounded_tolerance (h : Minima.Internal.RationalName m a b) (n : N M) :
    ∃ s, stretch (rank m n) s ≤ plus (stretch (rounded a b s) n) (pow s) := by
  rcases casesN (rank m n) with l|⟨u,l⟩
  · exact ⟨0,by rw [l,zero_stretch]; exact zle _⟩
  obtain ⟨s,d⟩ := rounded_reaches h (show u < rank m n by rw [l]; exact next _)
  refine ⟨plus n s,?_⟩
  rw [l,scaleSucc]
  apply monoL
  rw [comm n s,stretch_assoc,comm s n]
  exact stretch_mono _ d

theorem rational_to_dyadic (h : Minima.Internal.RationalLeftCE x m) :
    FirstJump.Internal.LeftCE x m := by
  obtain ⟨a,b,u,v,r⟩ := h
  have c := rounded_pc u v
  refine ⟨fun i => cp i (rounded a b i),ident.pair c,?_,?_,?_⟩
  · intro s t e
    obtain ⟨d,rfl⟩ := apart e
    rw [lo_cp,hi_cp,lo_cp,hi_cp,comm s d,stretch_assoc,comm d s]
    exact stretch_mono _ (rise_more c.1 (rounded_rise r) s d)
  · intro s n
    rw [lo_cp,hi_cp]
    exact ll (stretch_mono _ (rounded_low r _)) (le_of_lt (prefix_bound m n s))
  intro n
  simpa only [lo_cp,hi_cp] using rounded_tolerance r n

theorem leftCE_iff_rational :
    FirstJump.Internal.LeftCE x m ↔ Minima.Internal.RationalLeftCE x m :=
  ⟨dyadic_to_rational,rational_to_dyadic⟩

end FirstJump.Transfer.Internal
