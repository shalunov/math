import SharpActualEMLocalFailure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}
variable {p y m W Q D E' T' : V.obj}


/-- One selector value at i is the selector value in *every*
realization. This is independent of the higher evaluation at v. -/
theorem SharpEMRealizationTest.local_graph (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (low : sharpEMRealizingLevel V A γ σ σ L L i u U)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A u U Z B F T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (am : V.Map a V.omega K) (x : V.obj) :
    sharpEMLeastFailure V K O S d a x ↔ sharpEMLeastFailure V U Z T d a x :=
  sharp_actual_em_negative_graph G f g low.height.2.1 (q.local_closed G low f g)
    pc dc pd am x

/-- For fixed observed parameters every failure escaping the earlier
carrier leaves a common least failure in that carrier, even in the
absence of any failed ordinal trial. -/
theorem SharpEMRealizationTest.common_failure (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (am : V.Map a V.omega K) (bound : sharpEMBodyBound V d m)
    (fixed : sharpEMFixedPart V A γ a m) (fail : sharpEMLeastFailure V W Q T d a y)
    (out : ¬ V.mem y K) :
    ¬ sharpEMUniversal G d ∧ ∃ x, sharpEMLeastFailure V K O S d a x ∧
      sharpEMInst V W T d a x ∧
      ∀ u U R N B P, sharpEMRealizingLevel V A γ σ σ L L i u U →
        sharpEMCutFrame V A u U R N B P → sharpEMLeastFailure V U R P d a x := by
  obtain ⟨x,hx⟩ := q.fixed_local_failure G iy f g pc dc pd am bound fixed fail
  have iv := (q.ord iy).2.2.1
  have yes := sharp_actual_em_all_inside f g iv fail out x hx.1
  exact ⟨fun pos => hx.2.1 (sharp_actual_em_universal_inst G f g iv pos am hx.1 yes),
    x,hx,yes,fun _ _ _ _ _ _ low cap => (q.local_graph G low f cap pc dc pd am x).mp hx⟩

theorem SharpEMRealizationTest.all_positive_return (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (am : V.Map a V.omega K) (bound : sharpEMBodyBound V d m)
    (fixed : sharpEMFixedPart V A γ a m) (pos : sharpEMUniversal G d)
    (fail : sharpEMLeastFailure V W Q T d a y) : V.mem y K :=
  Classical.byContradiction fun out =>
    (q.common_failure G iy f g pc dc pd am bound fixed fail out).1 pos

end IU13B2.Dyadic.InternalTree.Loom
