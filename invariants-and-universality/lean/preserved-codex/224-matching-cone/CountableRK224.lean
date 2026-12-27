import Outer224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}

open IU224 (Action Preserves orbits orbit Layout passes dist UF)
variable (ad : AD M) (z : ZeroOne M) (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (act : Action M J H) (p : Preserves M J H b)
include ad z ci cj li lj u ha hb act p

theorem tested_push (hf : M.mem f (IU224.Witness M I G J H T))
    (tc : IU224.Tested M I G a e J H b d T U f)
    (hE : M.sub E (orbits M J H))
    (t : Typical M J (fun r => M.mem (IU224.sample M J H b r) E)) :
    Outer M I G a T U f (fun o => M.mem o E) := by
  obtain ⟨S,s,h,g⟩ := refinement ad z cj act hb p hE t
  have v {Γ : Type u} {A : Ctx M Γ} {o : Γ → M.obj} (w : V A o) :
      D A (fun t => passes M S (o t)) := by
    unfold passes Sets.atPair IU224.restrict IU224.graph
    repeat' first | with_reducible apply V.pick | fc1
    all_goals place224
  have b₀ := (layout_event ad z cj lj (P:=fun r => passes M S (IU224.sample M J H b r))
    (v (IU224.orbitV _ _ (IU224.drawV _ _ (V.root _))))).mp h
  obtain ⟨C,hC,sub,q⟩ := (outer_read ad z ci li u (P:=passes M S)
    (G:=G) (a:=a) (f:=f) v).mpr ((tc S s).mp b₀)
  exact ⟨C,hC,sub,fun t ht => (q _ ht).imp (fun _ hr => g _ (out_valid ha hf (sub _ ht) hr))⟩

theorem countable_iff (hf : M.mem f (IU224.Witness M I G J H T)) :
    IU224.Exact M I G a e J H b d T U f ↔ IU224.Tested M I G a e J H b d T U f := by
  refine ⟨IU224.transfer_tests (raw.mp ha) (raw.mp hb) u ((IU224.maps_iff _ _ _).mp hf),
    fun tc => (outer_exact ad z ci cj li lj u ha).mpr fun E hE => ?_⟩
  have fw {E : M.obj} := tested_push (E:=E) ad z ci cj li lj u ha hb act p hf tc
  refine ⟨fw hE,fun v => ?_⟩
  rcases decide_orbit z cj hb H E with h|h
  · exact h
  obtain ⟨D,q⟩ := sep (orbits M J H) (p:=fun o => ¬M.mem o E) (by fo)
  have l := fw (E:=D) (fun _ ht => ((q _).mp ht).1)
    (h.imp fun _ hr t => (q _).mpr ⟨sample_valid hb hr H,t⟩)
  obtain ⟨C,c,_,w⟩ := v
  obtain ⟨B,k,_,r⟩ := l
  exfalso
  apply u.proper
  apply IU224.combine u c k (fun _ ht => (M.empty_spec _ ht).elim)
  intro t ht hb'
  obtain ⟨_,_,a₁,a₂⟩ := realize (fair ad z) ci (typical_pair (w _ ht) (r _ hb'))
  exact (((q _).mp a₂).2 a₁).elim

theorem countable_RK :
    IU224.RK M I G a e J H b d T U ↔
      ∃ f, M.mem f (IU224.Witness M I G J H T) ∧ IU224.Family M I G a e J H b d T U f := by
  refine exists_congr fun f => and_congr_right fun hf =>
    ⟨IU224.forward_family (raw.mp ha) (raw.mp hb) act p u ad hf,fun h => ?_⟩
  exact (countable_iff ad z ci cj li lj u ha hb act p hf).mpr
    (IU224.family_tested (raw.mp hb) act p u h)

end Joined224
