import IU892CoinMarginal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N)
open IU821FO (OpenAt AllOpen)
universe u
variable {X : Type u} [L.Structure X] {w c mu a e : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw
local notation "Tape" => IU823FO.Real B

/-- For each internal j the increasing sequence of level approximants
covers the exceptional set. Apply continuity with the same dyadic cut
at that j, then the bounded prefix count from the selected code. -/
theorem small_null (hc : CantorSpace c w) (hm : Fair Z hw mu c) {E : Tape}
    (hE : IU821FO.Small E) (r : Region c (ExceptSet Z hw E) e) (he : BorelSet e c w) :
    NullBorel mu e c w := by
  refine dyadic_null Z hw hm.1 he (fun j hpos => ?_)
  obtain ⟨f,hf,q⟩ := row_graph Z hw (P:=fun n x => IU821FO.stage E j n (bits Z hw x)) (stage_family Z hw E j) c
  have hb (i b : X) (t : Get f i b) : BorelSet b c w :=
    stage_borel Z hw hc E j ⟨i,hf.domain t⟩ (q ⟨i,hf.domain t⟩ b t)
  have inc : Increasing f := by
    intro i k b d hik h1 h2 x hx
    let m : N B := ⟨i,hf.domain h1⟩
    let n : N B := ⟨k,hf.domain h2⟩
    obtain ⟨hxc,s⟩ := (q m _ h1 x).mp hx
    exact (q n _ h2 x).mpr ⟨hxc,IU821FO.stage_mono (m:=m) (n:=n) (.inr hik) _ s⟩
  obtain ⟨u,hu⟩ := Z.collect hf
  have sub : Sub e u := by
    intro x hx
    obtain ⟨hxc,s⟩ := (r x).mp hx
    obtain ⟨n,h⟩ := (IU821FO.covered E (bits Z hw x) j).mp (s j)
    obtain ⟨b,t⟩ := hf.2.1 _ n.ok
    exact (hu x).mpr ⟨_,b,n.ok,t,(q n _ t x).mpr ⟨hxc,h⟩⟩
  have h := Probability.mono Z hw hm.1 he (BorelSet.seq hu hf hb) sub hpos
  obtain ⟨s,hs,_,_,_,_,_,lim⟩ := hm.1
  have fm : MapTo f w s := ⟨hf, fun i b t => (hs b).mpr (hb i b t)⟩
  have code : RatCode (1 : N B).v (IU821FO.pow j).v w :=
    ⟨(1 : N B).ok,(IU821FO.pow j).ok,(0 : N B).v,IU821FO.pow_pos j⟩
  obtain ⟨i,b,t,d⟩ := (lim f u _ _ fm inc hu code).mp h
  exact stage_bound Z hw hm hE j ⟨i,hf.domain t⟩ (q ⟨i,hf.domain t⟩ b t) d

/-- The actual model graph, its bit code, and one exceptional code.
Both new sets are in the original membership-language Borel class. -/
theorem fair_certificate (ad : AD w) (hc : CantorSpace c w)
    (hm : Fair Z hw mu c) (ha : Sub a c) :
    ∃ T R G : X, ∃ C E : Tape, ∃ b e : X,
      (∀ x, x ∈ₘ c → ((bits Z hw x).v ∈ₘ T ↔ x ∈ₘ a)) ∧
      IU821FO.Typed B R ∧ IU821FO.Total B R ∧
      (∀ u v : Tape, IU821FO.Rel R u v ↔ IU892IndicatorBridge.Flag T u v) ∧
      IU821FO.Borel G C ∧ IU821FO.Small E ∧
      (∀ u v : Tape, ¬ AllOpen E u → IU821FO.Rel G u v → IU821FO.Rel R u v) ∧
      Region c (BitSet Z hw C) b ∧ BorelSet b c w ∧
      Region c (ExceptSet Z hw E) e ∧ NullBorel mu e c w ∧
      ∀ x, (¬ x ∈ₘ e) → (x ∈ₘ a ↔ x ∈ₘ b) := by
  obtain ⟨T,R,G,C,E,b,e,ht,t,u,f,g,h,matchG,rb,hb,re,he,r⟩ :=
    original_indicator Z hw ad hc ha
  exact ⟨T,R,G,C,E,b,e,ht,t,u,f,g,h,matchG,rb,hb,re,small_null Z hw hc hm h re he,r⟩

theorem fair_completed (ad : AD w) (hc : CantorSpace c w)
    (hm : Fair Z hw mu c) (ha : Sub a c) : Completed mu a c w := by
  obtain ⟨_,_,_,_,_,b,e,_,_,_,_,_,_,_,_,hb,_,he,r⟩ := fair_certificate Z hw ad hc hm ha
  exact ⟨ha,b,e,hb,he,r⟩

#check fair_certificate
#check fair_completed
#print axioms small_null
#print axioms fair_certificate
#print axioms fair_completed
end IU892Transfer
