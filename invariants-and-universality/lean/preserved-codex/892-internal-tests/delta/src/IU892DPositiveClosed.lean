import IU892DStripSequence

/-! Positive countable intersections of internal opens contain a positive
internal closed set, for every probability including those with atoms. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


theorem closed_meet (Z : ZF M) (hF : Graph F w) (hcl : ∀ i b, Get F i b → Closed b c w)
    (hk : MeetIn k c F w) : Closed k c w := by
  obtain ⟨e,he⟩ := Z.diff c k
  refine ⟨fun x hx => ((hk x).mp hx).1,e,he,fun x hx => ((he x).mp hx).1,?_⟩
  intro x hx
  obtain ⟨hxc,hxk⟩ := (he x).mp hx
  have hm : ∃ i b, Get F i b ∧ ¬ x ∈ₘ b := by
    by_contra h
    exact hxk ((hk x).mpr ⟨hxc,fun i b _ hb =>
      Classical.byContradiction fun hxb => h ⟨i,b,hb,hxb⟩⟩)
  obtain ⟨i,b,hb,hxb⟩ := hm
  obtain ⟨_,u,hu,hop⟩ := hcl i b hb
  obtain ⟨s,hs,hsx,hall⟩ := hop.2 x ((hu x).mpr ⟨hxc,hxb⟩)
  exact ⟨s,hs,hsx,fun y hy hsy => (he y).mpr ⟨hy,fun hyk =>
    ((hu y).mp (hall _ hy hsy)).2 (((hk y).mp hyk).2 i b (hF.domain hb) hb)⟩⟩

theorem positive_closed_inside (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hG : Graph G w) (hop : ∀ i b, Get G i b → OpenIn b c w)
    (ha : MeetIn a c G w) (hpos : ¬ NullBorel mu a c w) :
    ∃ k, Closed k c w ∧ Sub k a ∧ ¬ NullBorel mu k c w := by
  have ha' := meet_borel Z hG (fun _ _ h => open_borel Z hw hc (hop _ _ h)) ha
  have ht : ∃ d o, d ∈ₘ w ∧ One o ∧ PositiveAt mu a o d := by
    by_contra h
    exact hpos (null_of_budgets Z hw hm ha' (fun d hd _ o ho hv => h ⟨d,o,hd,ho,hv⟩))
  obtain ⟨d,o,hd,ho,hp⟩ := ht
  obtain ⟨f,hf,h⟩ := strip_sequence Z hw hc hm hG hop ha hp
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨F,hF,he⟩ := Z.makeMap w s (fun e =>
    Strip (e sndV) (e (par c)) (e (par G)) (e (par f)) (e (par c)) (e fstV))
    (by apply stripD) (by
      intro i _
      obtain ⟨v,hv⟩ := strip_exists Z c G f c i
      exact ⟨v,⟨(hs _).mpr hv.sub,hv⟩,fun t h' =>
        Z.ext fun y => (h'.2 y).trans (hv y).symm⟩)
  change ∀ i v, Get F i v → Strip v c G f c i at he
  have hcl := fun i v (hv : Get F i v) => (he i v hv).closed Z hw hc hG hf (hF.1.domain hv)
  have hbor := fun i v (hv : Get F i v) => closed_borel Z hw hc (hcl i v hv)
  obtain ⟨k,hk⟩ := Z.meet c F w
  refine ⟨k,closed_meet Z hF.1 hcl hk,?_,?_⟩
  · intro x hx
    obtain ⟨hxc,hx⟩ := (hk x).mp hx
    refine (ha x).mpr ⟨hxc,?_⟩
    intro i b hi hb
    obtain ⟨j,hj⟩ := Z.succ i
    have hjw := hw.1.2 i j hi hj
    obtain ⟨v,hv⟩ := hF.total hjw
    obtain ⟨n,hn⟩ := hf.total hi
    obtain ⟨u,hu⟩ := core_exists Z b c n
    exact hu.sub x (((he j v hv x).mp (hx j v hjw hv)).2 i b n u (BM.succ_hit hj) hb hn hu)
  · refine inter_nonnull Z hw hm hF.1 hbor ?_ hk ho hd ?_
    · exact fun i j u v hij hu hv => (he i u hu).antitone (he j v hv)
        (hw.transitive Z (hF.1.domain hv) i hij)
    · intro i v hv
      obtain ⟨b,hb,hpb⟩ := h i (hF.1.domain hv)
      refine hm.mono Z hw (hb.borel Z hw hc hG hf (hF.1.domain hv) ha') (hbor i v hv) ?_ hpb
      intro x hx
      obtain ⟨hxa,hx⟩ := (hb x).mp hx
      exact (he i v hv x).mpr ⟨ha'.1 x hxa,hx⟩

#check positive_closed_inside
#print axioms closed_meet
#print axioms positive_closed_inside
end DMeasure
end IU.SmallTests
