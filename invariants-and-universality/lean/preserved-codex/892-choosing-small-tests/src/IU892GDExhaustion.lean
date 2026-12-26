import IU892PushBoth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

/- Direct version for the distribution domain. Only the G-delta
positive-closed-piece lemma is needed, before arbitrary completion. -/
include Z hw hc hm ad in
theorem gd_exhaustion (h : GD d c w) :
    ∃ a, ClosedRows a c w ∧ Sub a d ∧ ∀ t, DiffSet t d a → NullBorel mu t c w := by
  obtain ⟨_,_,_,hW,words,_⟩ := Pairing.enumerations Z hw
  obtain ⟨_,hK,_⟩ := bijection Z hw
  obtain ⟨F,hF,p⟩ := inner_sequence Z hw ad hc ⟨hW,words⟩ hK d mu
  obtain ⟨a,u,_,s,hit⟩ := lower_extremum Z hw hc hm hK hF p
  have each (i v : X) (q : Get F i v) : Closed v c w ∧ Sub v d :=
    ⟨(p _ _ q).1,fun x xv => s _ ((u _).mpr ⟨i,v,hF.domain q,q,xv⟩)⟩
  have cl := fun i v q => (each i v q).1
  refine ⟨a,⟨F,hF,u,cl⟩,s,?_⟩
  intro t dt
  obtain ⟨b,e⟩ := Z.diff c a
  have gb : GD b c w := open_gap Z hw hF hF u u cl cl e
    (fun x => ⟨fun xb => ⟨xb,((e x).mp xb).2⟩,And.left⟩)
  have v : Cap t d b := by
    intro x; rw [dt x,e x]
    exact ⟨fun y => ⟨y.1,(h.borel Z hw hc).1 x y.1,y.2⟩,fun y => ⟨y.1,y.2.2⟩⟩
  obtain ⟨G,hg,o,m⟩ := h.cap Z hw hc gb v
  by_contra n
  obtain ⟨l,g,r,y⟩ := positive_closed_inside Z hw hc hm hg o m n
  exact y (increment_null Z hw hc hm hF u each hit g
    (fun x xl => ((dt x).mp (r x xl)).1) (fun x xa xl => ((dt x).mp (r x xl)).2 xa))

include Z hw hm hc ad in
theorem trim_domain (h : GD d c w) (full : FullOn mu d c w) :
    ∃ a, ClosedRows a c w ∧ Sub a d ∧ FullOn mu a c w := by
  obtain ⟨a,o,s,t⟩ := gd_exhaustion Z hw hc hm ad h
  obtain ⟨b,db⟩ := Z.diff c d
  obtain ⟨v,dv⟩ := Z.diff d a
  obtain ⟨z,j⟩ := Z.join b v
  refine ⟨a,o,s,rows_borel Z hw hc o,?_⟩
  intro x e
  apply null_sub Z hw hm ((rows_borel Z hw hc o).diff e)
    (null_join Z hw hm (full.2 _ db) (t _ dv) j)
  intro y yx
  have q := (e _).mp yx
  exact (j _).mpr ((Classical.em (y ∈ₘ d)).symm.imp
    (fun r => (db _).mpr ⟨q.1,r⟩) (fun r => (dv _).mpr ⟨r,q.2⟩))

#print axioms gd_exhaustion
#print axioms trim_domain
end IU892Transfer
