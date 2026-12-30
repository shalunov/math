import IU13BNativeRule5SignedDefs
import IU13BNativeRule5RankOps

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/- Extracts from IU13BNativeOrdinaryLanguages and IU13BNativeUnboundedNameThresholdBounds. -/
theorem native_ordinary_language_mono {W ρ i j P L I : V.obj}
    (h : levels V ρ W) (o : V.Ordinal ρ)
    (read : ∀ k, V.mem k I → ∀ p, V.mem p (V.app L k) ↔
      V.mem p P ∧ ordinaryFrozenLanguagePair V (V.app W k) k p)
    (ii : V.mem i I) (ji : V.mem j I) (jr : V.mem j (V.succ ρ)) (ij : V.mem i j) :
    V.sub (V.app L i) (V.app L j) := by
  intro p pm
  obtain ⟨pp,c,n,eq,scope⟩ := (read i ii p).mp pm
  apply (read j ji p).mpr
  refine ⟨pp,c,n,eq,?_⟩
  intro raw x nx
  rcases scope raw x nx with xm|rfl
  · exact .inl (h.mono o jr ij x xm)
  · exact .inl (h.ordinals o jr _ ij)

theorem native_packet_bounded_with_unbounded_names
    {α W i Raw Names Pack C Pool : V.obj}
    (ha : Inaccessible V α) (w : levels V α W) (ia : V.mem i α)
    (boundedRaw : V.sub Raw (V.app W α)) (prod : V.Product Raw Names Pack)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (read : ∀ p, V.mem p C ↔ V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) :
    V.sub C (V.app W α) := by
  intro p hp
  obtain ⟨pp,r,m,eq,low⟩ := (read _).mp hp
  obtain ⟨r',m',rr,mn,eq'⟩ := (prod _).mp pp
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq.symm.trans eq')
  have o := ha.1.1
  have i₁ := inaccessible_no_last_rank ha _ ia
  have r₁ : V.mem (V.app W (V.succ i)) (V.app W α) :=
    (w.2 _ (at_top _ _) _).mpr ⟨_,i₁,fun _ x => x⟩
  obtain ⟨D,dω,m0⟩ := names _ mn
  have dRank := rank_subset_mem w (rank_omega_mem ha w) dω
  have m1 : V.Map m D (V.app W (V.succ i)) := ⟨m0.1,fun x xx =>
    ⟨by
      rcases low _ _ (m0.2 _ xx).2 with xLow | e
      · exact w.mono o (below_top i₁) (at_top _ _) _ xLow
      · exact e.symm ▸ w.ordinals o (below_top i₁) _ (at_top _ _),
      (m0.2 _ xx).2⟩⟩
  have mr := rank_map_mem ha w dRank r₁ m1
  exact eq.symm ▸ rank_limit_closed_ordered w o (inaccessible_no_last_rank ha) (boundedRaw _ rr) mr

/-- Each entire i-language and truth row belongs to Vδ.
There is no uniform bound on Names. -/
theorem full_row_custody
    {δ H α i Raw Names Pack Pool C T S h : V.obj}
    (ha : Inaccessible V α) (w : levels V δ H) (od : V.Ordinal δ)
    (ad : V.mem α δ) (ia : V.mem i α)
    (boundedRaw : V.sub Raw (V.app H α)) (prod : V.Product Raw Names Pack)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (read : ∀ p, V.mem p C ↔ V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app H i) i p)
    (truth : typeTruth V C S h T) :
    V.mem C (V.app H δ) ∧ V.mem T (V.app H δ) := by
  obtain ⟨W,wa⟩ := w.restrict od ad
  rw [w.agree wa od (below_top ad) (below_top ia)] at read
  rw [w.agree wa od (below_top ad) (at_top _ _)] at boundedRaw
  have sub := native_packet_bounded_with_unbounded_names ha wa ia boundedRaw prod names read
  have ranked := w.lift_subset wa od ad sub
  exact ⟨ranked,rank_subset_mem w ranked (fun p pt => ((truth p).mp pt).1)⟩

end IU13B1.RankClock.Rule5
