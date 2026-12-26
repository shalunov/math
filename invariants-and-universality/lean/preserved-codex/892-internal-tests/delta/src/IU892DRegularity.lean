import IU892DSecond
import IU892DPairFinal
import IU892DPaste

/-! AD on this very model gives the Baire property for every internal subset of its Cantor space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

variable {A : M}

theorem local_game (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (ha : Sub A c)
    (alf : Alphabet W w) {H : M} (hH : Graph H w)
    (enum : ∀ h, (∃ i, Get H i h) ↔ ∃ n, n ∈ₘ w ∧ MapTo h n w) (hs : Word s w) :
    (∃ b, MeagerIn b c w ∧ ∀ x, x ∈ₘ A → Sub s x → x ∈ₘ b) ∨
      ∃ t, Word t w ∧ Sub s t ∧ ∃ b, MeagerIn b c w ∧
        ∀ x, x ∈ₘ c → Sub t x → ¬ x ∈ₘ A → x ∈ₘ b := by
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product r r
  obtain ⟨game,hg,he⟩ := Z.relation hp (fun e =>
      Payoff (e (par W)) (e (par s)) (e fstV) (e sndV) (e (par w)) (e (par c)) (e (par A)))
    (by apply D.Payoff)
  change ∀ x y, Get game x y ↔ x ∈ₘ r ∧ y ∈ₘ r ∧ Payoff W s x y w c A at he
  rcases ad r p game hr hp hg with ⟨F,hF,hwin⟩ | ⟨F,hF,hwin⟩
  · exact .inr (first_wins Z hw alf hr hc hH enum hF
      (fun y x h => ((he x y).mp (hwin y x h)).2.2))
  · exact .inl (second_wins Z hw alf hr hc hH enum hs ha hF
      (fun x y h v => hwin x y h ((he x y).mpr ⟨hF.1.1.domain h,hF.1.range h,v⟩)))

end BM

variable {w c A : M}

theorem arbitrary_baire (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (ha : Sub A c) : BaireIn A c w := by
  obtain ⟨W,J,H,hW,ew,hJ,ej,hH,eh⟩ := Pairing.enumerations Z hw
  exact baire_of_word_dichotomy Z hw ad hc ha hW ew hJ ej
    (fun _ hs => BM.local_game Z hw ad hc ha ⟨hW,ew⟩ hH eh hs)

theorem all_word_test_capture (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (ha : Sub A c) (h : HitsEveryWord A c w) :
    ∃ e, MeagerIn e c w ∧ DiffSet e c A :=
  comeager_of_nonmeager_tests Z hw hc (arbitrary_baire Z hw ad hc ha) h

theorem raw_test_baire (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) {b z t u E x U : M}
    (hU : Sub U c) (h : TestSection b z t u E x U) : BaireIn b c w :=
  arbitrary_baire Z hw ad hc (fun y hy => hU y ((h y).mp hy).1)

#check BM.local_game
#check arbitrary_baire
#check all_word_test_capture
#check raw_test_baire
#print axioms BM.local_game
#print axioms arbitrary_baire
#print axioms all_word_test_capture
#print axioms raw_test_baire
end IU.SmallTests
