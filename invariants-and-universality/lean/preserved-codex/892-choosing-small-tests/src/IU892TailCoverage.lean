import IU892VerticalBudget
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

theorem tail_accepts (t' : TailOf a F m w) (im : ¬ i ∈ₘ m) (iw : i ∈ₘ w)
    (e : Get F i b) (acc : AcceptedPair z t z b x y) : AcceptedPair z t z a x y := by
  have sub : Sub b a := fun r rb => (t' _).mpr ⟨i,b,iw,im,e,rb⟩
  obtain ⟨r,q,p⟩ := acc
  refine ⟨r,q,?_⟩
  rcases p with ⟨hz,h⟩ | ⟨hz,v,g,l,op,lb⟩
  · exact .inl ⟨hz,sub r h⟩
  exact .inr ⟨hz,v,g,l,op,sub l lb⟩

include Z hw hc ad in
theorem each_tail (hf : Graph F w) (u : Survives F z t x c w)
    (mw : m ∈ₘ w) (v : TailOf a F m w) :
    ∃ e, MeagerIn e c w ∧ ∀ y, y ∈ₘ e ↔ (y ∈ₘ c ∧ ¬ AcceptedPair z t z a x y) := by
  obtain ⟨d,k⟩ := Z.test_section z t z a x c
  have hit : HitsEveryWord d c w := by
    intro s hs
    obtain ⟨j,E,U,high,g,q,b,f,non⟩ := u m mw s hs
    refine ⟨b,?_,fun y yb => ((q _).mp ((f _).mp yb).1).2,non⟩
    intro y yb
    obtain ⟨yU,h⟩ := (f _).mp yb
    exact (k _).mpr ⟨((q _).mp yU).1,tail_accepts v high (hf.domain g) g h⟩
  obtain ⟨e,me,hd⟩ := all_word_test_capture Z hw ad hc
    (fun y yd => ((k _).mp yd).1) hit
  refine ⟨e,me,fun y => (hd y).trans ⟨?_,?_⟩⟩
  · exact fun ⟨yc,h⟩ => ⟨yc,fun g => h ((k _).mpr ⟨yc,g⟩)⟩
  exact fun ⟨yc,h⟩ => ⟨yc,fun g => h ((k _).mp g).2⟩

include Z hw hc ad in
theorem all_tails (hf : Graph F w) (u : Survives F z t x c w)
    (ht : Graph T w) (r : ∀ i a, Get T i a → TailOf a F i w) :
    ∃ b, MeagerIn b c w ∧ ∀ y, y ∈ₘ c → ¬ y ∈ₘ b →
      ∀ i a, Get T i a → AcceptedPair z t z a x y := by
  obtain ⟨G,hG,s⟩ := build Z w (fun v => ∃ a, Get (v (par T)) (v fstV) a ∧
    ∀ y, y ∈ₘ v sndV ↔ (y ∈ₘ v (par c) ∧
    ¬ AcceptedPair (v (par z)) (v (par t)) (v (par z)) a (v (par x)) y))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.all; apply D.iff; apply D.atom
        apply D.conj; apply D.atom; apply D.neg; apply D.AcceptedPair)
    (by intro i iw
        obtain ⟨a,g⟩ := ht.2.1 _ iw
        obtain ⟨e,_,q⟩ := each_tail Z hw hc ad hf u iw (r _ _ g)
        refine ⟨e,⟨a,g,q⟩,?_⟩
        rintro b ⟨a',g',q'⟩
        obtain rfl := ht.2.2 _ _ _ g' g
        exact Z.ext fun y => (q' y).trans (q y).symm)
  change ∀ i e, Get G i e → ∃ a, Get T i a ∧
    ∀ y, y ∈ₘ e ↔ (y ∈ₘ c ∧ ¬ AcceptedPair z t z a x y) at s
  obtain ⟨b,hb⟩ := Z.collect hG
  refine ⟨b,meager_seqUnion Z hw ad hc hG ?_ hb,?_⟩
  · intro i e f
    obtain ⟨a,g,p⟩ := s i e f
    obtain ⟨d,md,q⟩ := each_tail Z hw hc ad hf u (hG.domain f) (r _ _ g)
    exact md.down (fun y ye => (q _).mpr ((p _).mp ye))
  intro y yc yb i a g
  obtain ⟨e,f⟩ := hG.2.1 _ (ht.domain g)
  obtain ⟨a',g',p⟩ := s _ _ f
  obtain rfl := ht.2.2 _ _ _ g' g
  by_contra l
  exact yb ((hb y).mpr ⟨i,e,hG.domain f,f,(p y).mpr ⟨yc,l⟩⟩)

#print axioms each_tail
#print axioms all_tails
end IU892Transfer
