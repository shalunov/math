import SharpActualEMCrossRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}
variable {p y m W Q D E' T' : V.obj}


/-- Same point, same assignment and same root. Every realizing
structure asserts the universal statement. At the designated cut
it has a least failed instance outside K. -/
def sharpEMCrossVerticalRank (G : SharpEMDecoder V) (A γ σ L i K E S W Q T : V.obj)
    (H : V.obj → Prop) :=
  ∃ p d a y, V.mem p G.C ∧ V.mem d G.C ∧ V.atPair G.Bdy p d ∧
    V.atPair S p a ∧
    (∀ c b, V.mem c G.C → V.mem b E → V.mem (V.app G.K c) (V.app G.K p) →
      (V.atPair S c b ↔ V.atPair T c b)) ∧
    V.Map a V.omega K ∧ sharpEMLeastFailure V W Q T d a y ∧ ¬ V.mem y K ∧
    ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∧ ¬ sharpEMGuarded G d ∧
    (∀ m, sharpEMBodyBound V d m → ∃ h, V.mem h m ∧
      V.app a h ≠ A ∧ ¬ V.mem (V.app a h) (V.succ γ)) ∧
    (∀ x, V.mem x K → sharpEMInst V W T d a x) ∧
    ∀ u U R N B P, sharpEMRealizingLevel V A γ σ σ L L i u U →
      sharpEMCutFrame V A u U R N B P → ¬ sharpEMAdherent V H u ∧
        V.atPair P p a ∧ ∀ x, V.mem x U → sharpEMInst V U P d a x

theorem SharpEMRealizationTest.cross_vertical_rank (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T)
    (bad : ¬ sharpEMNegativeClosed G K W Q T) :
    sharpEMCrossVerticalRank G A γ σ L i K E S W Q T H := by
  obtain ⟨_,gi,iv,lim⟩ := q.ord iy
  have ak := (sharp_actual_em_history_mark q.facts.mark f.1.1 gi
    (sharp_actual_em_order_last f.1.2)).2.1
  have kw := sharp_actual_em_cut_sub f g iv
  have diff : ∃ c a, V.mem c C ∧ V.mem a E ∧ ¬ (V.atPair S c a ↔ V.atPair T c a) := by
    apply Classical.byContradiction
    intro none
    exact bad ((sharp_actual_em_negative_closed_iff G f g iv).mpr fun c a cc ae =>
      Classical.byContradiction fun no => none ⟨c,a,cc,ae,no⟩)
  obtain ⟨c,b,cc,be,no⟩ := diff
  obtain ⟨p,a,d,pc,ae,yes,miss,dc,pd,lower,inside⟩ :=
    sharp_actual_em_cross_rank G f.2 g.2 kw cc be no
  have am := (sharp_actual_em_cut_stock f _).mp ae
  obtain ⟨y,fail⟩ := (sharp_actual_em_negative_domain G g pc dc pd
    (sharp_em_map_widen am kw)).mpr miss
  have out := fun yk => fail.2.1 (inside y yk)
  refine ⟨p,d,a,y,pc,dc,pd,yes,lower,am,fail,out,
    fun qf => out (sharp_actual_em_quantifier_return G f g iv lim ak dc qf am fail),
    fun guard => out (sharp_actual_em_guarded_return G f g iv dc guard am fail),
    ?_,inside,?_⟩
  · intro m bound
    apply Classical.byContradiction
    intro none
    have fixed : sharpEMFixedPart V A γ a m := fun h hm =>
      Classical.byContradiction fun e => none ⟨h,hm,fun l => e (.inl l),fun r => e (.inr r)⟩
    exact (sharp_actual_em_negative_domain G f pc dc pd am).mp
      (q.fixed_local_failure G iy f g pc dc pd am bound fixed fail) yes
  intro u U R N B P low cap
  have ku := sharp_actual_em_cut_sub f cap low.height.2.1
  have au := sharp_em_map_widen am ku
  have live := (q.local_truth G low f cap p a
    ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ pc) ae).mp yes
  refine ⟨?_,live,(sharp_actual_em_quantifier_clause G cap.2 pc dc pd au).mp live⟩
  intro hu
  have here := (sharp_actual_em_adherent_graph G q.facts.bound q.facts.mark q.tail
    (.inl q.hv) hu g cap kw ku pc dc pd am y).mp fail
  exact (sharp_actual_em_negative_domain G cap pc dc pd au).mp ⟨y,here⟩ live

/-- If the least failed object belongs to a realizing carrier, the
pushed assignment separates that carrier from W at the strictly lower
body rank. No height comparison between u and v is required. -/
theorem sharp_actual_em_cross_rank_descent (G : SharpEMDecoder V)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (f : sharpEMCutFrame V A u U R C E S) (g : sharpEMCutFrame V A v W Q D F T)
    (au : V.Map a V.omega U) (aw : V.Map a V.omega W)
    (live : V.atPair S p a) (fail : sharpEMLeastFailure V W Q T d a y) (yu : V.mem y U) :
    V.mem (V.app G.K d) (V.app G.K p) ∧
      ∃ b, V.mem b E ∧ V.mem b F ∧ sharpAssignmentPush V a b y ∧
        V.atPair S d b ∧ ¬ V.atPair T d b := by
  obtain ⟨b,bm,ab,yes⟩ := (sharp_actual_em_quantifier_clause G f.2 pc dc pd au).mp live _ yu
  obtain ⟨b',bm',ab'⟩ := sharp_assignment_push_exists fail.1 aw
  have eq : b = b' := by
    apply V.laws.ext
    intro z
    have same (l) (lw : V.mem l V.omega) : V.app b l = V.app b' l := by
      rcases V.pred _ lw with rfl|⟨h,hw,rfl⟩
      · exact (map_at bm ab.1).trans (map_at bm' ab'.1).symm
      · exact (map_at bm (ab.2 _ _ _ hw rfl (au.2 _ hw).2)).trans
          (map_at bm' (ab'.2 _ _ _ hw rfl (aw.2 _ hw).2)).symm
    constructor
    · intro zb
      obtain ⟨l,lw,rfl⟩ := bm.1 _ zb
      rw [same _ lw]
      exact (bm'.2 _ lw).2
    · intro zb
      obtain ⟨l,lw,rfl⟩ := bm'.1 _ zb
      rw [← same _ lw]
      exact (bm.2 _ lw).2
  subst b'
  exact ⟨G.decrease _ _ pc dc (.inr (.inr pd)),b,(sharp_actual_em_cut_stock f _).mpr bm,
    (sharp_actual_em_cut_stock g _).mpr bm',ab,yes,fun no => fail.2.1 ⟨b,bm',ab,no⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
