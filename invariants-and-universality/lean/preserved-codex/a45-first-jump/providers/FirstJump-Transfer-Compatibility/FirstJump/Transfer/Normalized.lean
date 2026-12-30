import FirstJump.Transfer.Presentations

/-! The two normalized dyadic formats. In the terminating case strict
rounding need not attain the terminal prefix, so use that finite prefix
itself as the program parameter. This is an existential equivalence. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}} {x m : Real M} {a : Fn M} {n : N M}
open Classical Computes
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem terminal_name (h : ¬∃ d, stretch (rank m n) d < rank m (plus n d)) (x : Real M) :
    ∃ f, Computes (bit x) f ∧ Name m f := by
  let f := fun t => if t < n then 0 else stretch (rank m n) (cut t n)
  have c : Computes (bit x) f :=
    ident.iflt (kon n) (kon 0) (shiftPC (kon _) (ident.cut (kon _)))
  have exact_tail (t : N M) (l : n ≤ t) : f t = rank m t := by
    unfold f
    rw [ite_eq_right (nlt l)]
    obtain ⟨d,rfl⟩ := apart l
    rw [Exit.cut_plus]
    exact anti (rankLower m n d) ((total _ _).resolve_right fun e => h ⟨d,e⟩)
  have low (i) : f i ≤ rank m i := by
    rcases total n i with q|q
    · exact Or.inl (exact_tail i q)
    rw [show f i = 0 from ite_eq_left q]
    exact zle _
  refine ⟨f,c,anti (by simpa only [rank_zero] using low 0) (zle _),?_,low,?_⟩
  · intro i
    rcases total n i with q|q
    · rw [exact_tail i q,exact_tail (S i) (ll q (le_of_lt (next _)))]
      exact (rank_interval m i).1
    rw [show f i = 0 from ite_eq_left q,ev,p0]
    exact zle _
  intro i
  refine ⟨n,?_⟩
  rw [exact_tail _ (leQ _ _)]
  exact rankLower _ _ _

theorem rational_name_all (h : Minima.Internal.RationalLeftCE x m) :
    ∃ a, Computes (bit x) a ∧ Name m a := by
  by_cases b : ∀ i, ∃ d, stretch (rank m i) d < rank m (plus i d)
  · obtain ⟨a,c,u,v,q⟩ := h
    refine ⟨rounded a c,rounded_pc u v,?_,rounded_rise q,rounded_low q,?_⟩
    · exact anti (by simpa only [rank_zero] using rounded_low q 0) (zle _)
    intro i
    obtain ⟨d,g⟩ := b i
    obtain ⟨s,t⟩ := rounded_reaches q g
    refine ⟨plus d s,?_⟩
    rw [stretch_assoc,← IU821FO.add_assoc]
    exact t
  obtain ⟨_,d⟩ := not_forall.mp b
  exact terminal_name d x

theorem name_minima (u : Computes (bit x) a) (h : Name m a) :
    Minima.Internal.LeftCE x m := by
  refine ⟨a,u,h.zero,?_,fun i => ⟨i,stretch_mono _ (h.low i)⟩,?_⟩
  · intro s t l
    obtain ⟨d,rfl⟩ := apart l
    rw [comm s d,stretch_assoc,comm d s]
    exact stretch_mono _ (rise_more u.1 h.rise s d)
  intro i
  obtain ⟨d,r⟩ := h.near i
  refine ⟨plus i d,?_⟩
  rw [comm i d,stretch_assoc,comm d i]
  exact stretch_mono _ r

theorem minima_iff_rational :
    Minima.Internal.LeftCE x m ↔ Minima.Internal.RationalLeftCE x m :=
  ⟨Minima.Internal.LeftCE.rational,fun h => let ⟨_,u,r⟩ := rational_name_all h; name_minima u r⟩

theorem dyadic_iff_name :
    FirstJump.Internal.LeftCE x m ↔ ∃ a, Computes (bit x) a ∧ Name m a := by
  refine ⟨fun h => rational_name_all (dyadic_to_rational h),?_⟩
  rintro ⟨_,c,p⟩
  exact rational_to_dyadic (name_minima c p).rational

end FirstJump.Transfer.Internal
