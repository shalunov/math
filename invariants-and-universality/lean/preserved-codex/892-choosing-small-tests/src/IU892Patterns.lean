import IU892GridRows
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

def Pattern (r y F n o : X) := ∀ i a, i ∈ₘ n → Get F i a → (y ∈ₘ a ↔ Get r i o)

def Cell (a r F n c o : X) := ∀ x, x ∈ₘ a ↔ x ∈ₘ c ∧ Pattern r x F n o

theorem patternD {α : Type*} (r y F n o : α) :
    D fun e : α → X => Pattern (e r) (e y) (e F) (e n) (e o) := by
  unfold Pattern
  apply D.all; apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.Get
  apply D.iff; apply D.atom; apply D.Get

include Z hw in
theorem cell_borel {o r : X} (nw : n ∈ₘ w) (hF : Graph F w)
    (bor : ∀ i a, Get F i a → BorelSet a c w) (e : Cell a r F n c o) :
    BorelSet a c w := by
  obtain ⟨G,hG,g⟩ := Grouped.build Z w (fun v => ∀ y, y ∈ₘ v sndV ↔ y ∈ₘ v (par c) ∧
    (v fstV ∈ₘ v (par n) → ∀ t, Get (v (par F)) (v fstV) t →
      (y ∈ₘ t ↔ Get (v (par r)) (v fstV) (v (par o)))))
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.imp
        apply D.atom; apply D.all; apply D.imp; apply D.Get; apply D.iff; apply D.atom; apply D.Get)
    (by intro i _
        obtain ⟨b,h⟩ := Z.cut c (fun v => v (param i) ∈ₘ v (param n) →
          ∀ t, Get (v (param F)) (v (param i)) t → (v arg ∈ₘ t ↔ Get (v (param r)) (v (param i)) (v (param o))))
          (by apply D.imp; apply D.atom; apply D.all; apply D.imp; apply D.Get
              apply D.iff; apply D.atom; apply D.Get)
        exact ⟨b,h,fun _ h' => Z.ext fun y => (h' y).trans (h y).symm⟩)
  change ∀ i b, Get G i b → ∀ y, y ∈ₘ b ↔ y ∈ₘ c ∧
    (i ∈ₘ n → ∀ t, Get F i t → (y ∈ₘ t ↔ Get r i o)) at g
  refine meet_borel Z hG ?_ ?_
  · intro i b v
    obtain ⟨t,l⟩ := hF.2.1 i (hG.domain v)
    by_cases h : i ∈ₘ n
    · by_cases p : Get r i o
      · have eq : b = t := Z.ext fun y => (g i b v y).trans ⟨fun m => (m.2 h _ l).mpr p,
          fun m => ⟨(bor _ _ l).1 y m,fun _ t' q => hF.2.2 _ _ _ l q ▸ iff_of_true m p⟩⟩
        exact eq.symm ▸ bor _ _ l
      exact (bor _ _ l).diff fun y => (g _ _ v y).trans ⟨fun m => ⟨m.1,fun u => p ((m.2 h _ l).mp u)⟩,
        fun m => ⟨m.1,fun _ t' q => hF.2.2 _ _ _ l q ▸ iff_of_false m.2 p⟩⟩
    have eq : b = c := Z.ext fun y => (g _ _ v y).trans ⟨And.left,fun yc => ⟨yc,fun s => (h s).elim⟩⟩
    subst b
    exact ⟨BM.sub_refl _,fun _ p => p.1.2.1⟩
  intro x
  refine (e x).trans ⟨fun m => ⟨m.1,fun i b _ p => (g _ _ p x).mpr ⟨m.1,fun q _ s => m.2 i _ q s⟩⟩,
    fun m => ⟨m.1,?_⟩⟩
  intro i t k l
  have iw := hw.closed Z nw _ k
  obtain ⟨b,v⟩ := hG.2.1 i iw
  exact ((g _ _ v _).mp (m.2 i b iw v)).2 k t l

#print axioms cell_borel
end IU892Transfer
