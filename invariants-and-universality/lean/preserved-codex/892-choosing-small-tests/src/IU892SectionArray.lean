import IU892CheapSections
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

variable (ad : AD w)

theorem raw_misses (Z : ZF X) (w c s x n b : X) :
    ∃ H, Graph H w ∧ ∀ i a, Get H i a → ∀ y, y ∈ₘ a ↔ y ∈ₘ c ∧ ¬ y ∈ₘ b ∧
      ¬ ∃ E r, Get s i E ∧ Child r x n y c ∧ r ∈ₘ E := by
  refine Grouped.build Z w (fun v => ∀ y, y ∈ₘ v sndV ↔ y ∈ₘ v (par c) ∧ ¬ y ∈ₘ v (par b) ∧
    ¬ ∃ E r, Get (v (par s)) (v fstV) E ∧ Child r (v (par x)) (v (par n)) y (v (par c)) ∧ r ∈ₘ E)
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.conj
        apply D.neg; apply D.atom; apply D.neg; apply D.ex; apply D.ex; apply D.conj; apply D.Get
        apply D.conj; apply D.Child; apply D.atom) ?_
  intro i _
  obtain ⟨a,h⟩ := Z.cut c (fun v => ¬ v arg ∈ₘ v (param b) ∧
    ¬ ∃ E r, Get (v (param s)) (v (param i)) E ∧
      Child r (v (param x)) (v (param n)) (v arg) (v (param c)) ∧ r ∈ₘ E)
    (by apply D.conj; apply D.neg; apply D.atom; apply D.neg; apply D.ex; apply D.ex
        apply D.conj; apply D.Get; apply D.conj; apply D.Child; apply D.atom)
  exact ⟨a,h,fun _ e => Z.ext fun y => (e y).trans (h y).symm⟩

include hc hm ad in
theorem section_array {d q : N B} (d0 : 0 < d) (q0 : 0 < q) (x n : X)
    (bb : BorelSet b c w) (bd : Budget mu b (threshold q (plus d d)).v)
    (gs : Graph s m) :
    ∃ F, Graph F w ∧ (∀ i a, Get F i a → BorelSet a c w) ∧
      (∀ i a E, Get F i a → Get s i E → ¬ Cheap mu E x n c w d.v →
        PositiveAt mu a (1 : N B).v (plus d d).v) ∧
      (∀ i a y, Get F i a → y ∈ₘ a → ¬ y ∈ₘ b ∧
        ∀ E r, Get s i E → Child r x n y c → ¬ r ∈ₘ E) := by
  obtain ⟨H,hH,h⟩ := raw_misses Z w c s x n b
  obtain ⟨F,t,f,nt,g⟩ := simultaneous_inner Z hw ad hc hm hH
    (fun _ _ p _ u => ((h _ _ p _).mp u).1)
  have r (i a : X) (p : Get F i a) : BorelSet a c w ∧
      ∀ y, (y ∈ₘ a → ¬ y ∈ₘ b ∧ ¬ ∃ E v, Get s i E ∧ Child v x n y c ∧ v ∈ₘ E) ∧
      (y ∈ₘ c → ¬ y ∈ₘ b → ¬ y ∈ₘ t → ¬ y ∈ₘ a →
        ∃ E v, Get s i E ∧ Child v x n y c ∧ v ∈ₘ E) := by
    obtain ⟨u,l⟩ := hH.2.1 i (f.domain p)
    obtain ⟨ba,m,z⟩ := g _ _ _ l p
    exact ⟨ba,fun y => ⟨fun ya => ((h _ _ l _).mp (m _ ya)).2,
      fun yc yb yt ya => Classical.byContradiction fun e =>
        ya (z _ ((h _ _ l _).mpr ⟨yc,yb,e⟩) yt)⟩⟩
  refine ⟨F,f,fun _ _ p => (r _ _ p).1,?_,?_⟩
  · intro i a E p l ne
    by_contra lo
    obtain ⟨ba,u⟩ := r _ _ p
    apply ne
    apply cheap_of_estimate Z hw hm d0 q0 nt bb bd ba (fun _ y z => ((u _).1 z).1 y) _ lo
    intro y yc yb yt ya
    obtain ⟨E',v,o,k,t⟩ := (u _).2 yc yb yt ya
    exact ⟨v,k,gs.2.2 _ _ _ o l ▸ t⟩
  intro i a y p ya
  obtain ⟨yb,no⟩ := ((r _ _ p).2 y).1 ya
  exact ⟨yb,fun _ _ e v t => no ⟨_,_,e,v,t⟩⟩

#print axioms section_array
end IU892Transfer
