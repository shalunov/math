import SharpActualEMCommonFailure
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
def sharpEMVertical (G : SharpEMDecoder V) (A γ σ L i K W Q T : V.obj)
    (H : V.obj → Prop) :=
  ∃ p d a y, V.mem p G.C ∧ V.mem d G.C ∧ V.atPair G.Bdy p d ∧
    V.Map a V.omega K ∧ sharpEMLeastFailure V W Q T d a y ∧ ¬ V.mem y K ∧
    ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∧ ¬ sharpEMGuarded G d ∧
    (∀ m, sharpEMBodyBound V d m → ∃ h, V.mem h m ∧
      V.app a h ≠ A ∧ ¬ V.mem (V.app a h) (V.succ γ)) ∧
    (∀ x, V.mem x K → sharpEMInst V W T d a x) ∧
    ∀ u U R N B P, sharpEMRealizingLevel V A γ σ σ L L i u U →
      sharpEMCutFrame V A u U R N B P → ¬ sharpEMAdherent V H u ∧
        V.atPair P p a ∧ ∀ x, V.mem x U → sharpEMInst V U P d a x

theorem SharpEMRealizationTest.vertical (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T) :
    ¬ sharpEMNegativeClosed G K W Q T ↔ sharpEMVertical G A γ σ L i K W Q T H := by
  constructor
  · intro bad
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
    obtain ⟨p,a,d,_,_,pc,ae,yes,miss,dc,pd,_,_,_,_,_,_,_,inside⟩ :=
      sharp_actual_em_slice_counterexample G f.2 g.2 kw cc be no
    have am := (sharp_actual_em_cut_stock f _).mp ae
    obtain ⟨y,fail⟩ := (sharp_actual_em_negative_domain G g pc dc pd
      (sharp_em_map_widen am kw)).mpr miss
    have out := fun yk => fail.2.1 (inside y yk).2
    refine ⟨p,d,a,y,pc,dc,pd,am,fail,out,
      fun qf => out (sharp_actual_em_quantifier_return G f g iv lim ak dc qf am fail),
      fun guard => out (sharp_actual_em_guarded_return G f g iv dc guard am fail),
      ?_,fun x xk => (inside x xk).2,?_⟩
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
  · rintro ⟨p,d,a,y,pc,dc,pd,am,fail,out,_⟩ cl
    exact out (cl p d a y pc dc pd am fail)

end IU13B2.Dyadic.InternalTree.Loom
