import SharpActualEMCrossReadBound
import SharpActualEMCrossOutside
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- First disagreement after adding b, with a rank-minimal code over
the enlarged ordinal alphabet. Every adequate prefix must see b. -/
def sharpEMCrossCritical (G : SharpEMDecoder V) (A K S T b : V.obj) :=
    ∃ a c, V.Map a V.omega K ∧
      (∀ h, V.mem h V.omega → V.app a h = A ∨ V.mem (V.app a h) (V.succ b)) ∧
      V.mem c G.C ∧ ¬ (V.atPair S c a ↔ V.atPair T c a) ∧
      (∀ d z, V.mem d G.C → V.mem (V.app G.K d) (V.app G.K c) → V.Map z V.omega K →
        (∀ h, V.mem h V.omega → V.app z h = A ∨ V.mem (V.app z h) (V.succ b)) →
        (V.atPair S d z ↔ V.atPair T d z)) ∧
      ∀ m, V.mem m V.omega → (∀ z, V.Map z V.omega K →
        (∀ h, V.mem h m → V.app a h = V.app z h) →
        (V.atPair S c a ↔ V.atPair S c z) ∧ (V.atPair T c a ↔ V.atPair T c z)) →
        ∃ h, V.mem h m ∧ V.app a h = b

/-- Two minimizations at the same cut. The unrestricted least rank
may be smaller. No identity of the two witnesses is asserted. -/
def sharpEMCrossVertical (G : SharpEMDecoder V) (A γ σ L i K E S W Q T : V.obj)
    (H : V.obj → Prop) :=
  ∃ b p d a y, V.mem b i ∧ V.mem γ b ∧ V.mem V.omega b ∧
    (¬ ∃ e, V.mem e b ∧ b = V.succ e) ∧ sharpEMCrossSegment V A K G.C S T b ∧
    sharpEMCrossCritical G A K S T b ∧
    V.mem p G.C ∧ V.mem d G.C ∧ V.atPair G.Bdy p d ∧ V.atPair S p a ∧
    (∀ c z, V.mem c G.C → V.mem z E → V.mem (V.app G.K c) (V.app G.K p) →
      (V.atPair S c z ↔ V.atPair T c z)) ∧
    V.Map a V.omega K ∧ sharpEMLeastFailure V W Q T d a y ∧ ¬ V.mem y K ∧
    ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∧ ¬ sharpEMGuarded G d ∧
    (∀ x, V.mem x K → sharpEMInst V W T d a x) ∧
    (∀ u U R N B P, sharpEMRealizingLevel V A γ σ σ L L i u U →
      sharpEMCutFrame V A u U R N B P → ¬ sharpEMAdherent V H u ∧
        V.atPair P p a ∧ ∀ x, V.mem x U → sharpEMInst V U P d a x) ∧
    ∀ u U, sharpEMRealizingLevel V A γ σ σ L L i u U →
      ∃ N, SharpEMCrossCommon V A U W N ∧ V.sub b N ∧ ¬ V.mem b N ∧
        (∀ z, V.Map z V.omega K → (∀ h, V.mem h V.omega → V.mem (V.app z h) N) →
          ∀ c, V.mem c G.C → (V.atPair S c z ↔ V.atPair T c z)) ∧
        ∀ m, sharpEMBodyBound V d m → ∃ h, V.mem h m ∧ ¬ V.mem (V.app a h) N

theorem SharpEMRealizationTest.cross_vertical (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (cut : sharpEMCutFrame V A v W Q D F T) :
    ¬ sharpEMNegativeClosed G K W Q T ↔ sharpEMCrossVertical G A γ σ L i K E S W Q T H := by
  constructor
  · intro bad
    obtain ⟨b,bi,gb,wb,lim,old,fail,omitted⟩ := (q.cross_break G iy f cut).mp bad
    obtain ⟨p,d,a,y,pc,dc,pd,yes,lower,am,least,out,deep,guard,_,inside,all⟩ :=
      q.cross_vertical_rank G iy f cut bad
    have kw := sharp_actual_em_cut_sub f cut (q.ord iy).2.2.1
    have ak := (sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord iy).2.1
      (sharp_actual_em_order_last f.1.2)).2.1
    have no := (sharp_actual_em_negative_domain G cut pc dc pd (sharp_em_map_widen am kw)).mp
      ⟨y,least⟩
    refine ⟨b,p,d,a,y,bi,gb,wb,lim,old,sharp_actual_em_cross_read_bound G f.2 cut.2 kw ak old fail,
      pc,dc,pd,yes,lower,am,least,out,deep,guard,inside,all,?_⟩
    intro u U low
    obtain ⟨N,h,bn,nb,read⟩ := omitted u U low
    exact ⟨_,h,bn,nb,read,sharp_actual_em_cross_outside G f cut kw ak h.mark read pc dc pd am yes no⟩
  rintro ⟨_,p,d,a,y,_,_,_,_,_,_,pc,dc,pd,_,_,am,least,out,_⟩ cl
  exact out (cl p d a y pc dc pd am least)

end IU13B2.Dyadic.InternalTree.Loom
