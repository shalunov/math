import IU892AboveCheap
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

def CheapList (s t mu n c w d H : X) := ∃ m, Graph s m ∧ Graph t m ∧
  ∀ i E a, Get s i E → Get t i a → ∀ x, x ∈ₘ a ↔ x ∈ₘ H ∧ Cheap mu E x n c w d

def CheapLevel (f g mu n c w d H : X) := Graph g w ∧ ∀ k s t, Get f k s → Get g k t →
  CheapList s t mu n c w d H

def CheapBank (R V mu n c w d H : X) := Graph V w ∧ ∀ j f g, Get R j f → Get V j g →
  CheapLevel f g mu n c w d H

theorem cheapListD {α : Type*} (s t mu n c w d H : α) :
    D fun e : α → X => CheapList (e s) (e t) (e mu) (e n) (e c) (e w) (e d) (e H) := by
  unfold CheapList
  apply D.ex; apply D.conj; apply D.Graph; apply D.conj; apply D.Graph
  apply D.all; apply D.all; apply D.all; apply D.imp; apply D.Get; apply D.imp; apply D.Get
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply cheapD

theorem cheapLevelD {α : Type*} (f g mu n c w d H : α) :
    D fun e : α → X => CheapLevel (e f) (e g) (e mu) (e n) (e c) (e w) (e d) (e H) := by
  unfold CheapLevel
  apply D.conj; apply D.Graph; apply D.all; apply D.all; apply D.all
  apply D.imp; apply D.Get; apply D.imp; apply D.Get; apply cheapListD

theorem cheapBankD {α : Type*} (R V mu n c w d H : α) :
    D fun e : α → X => CheapBank (e R) (e V) (e mu) (e n) (e c) (e w) (e d) (e H) := by
  unfold CheapBank
  apply D.conj; apply D.Graph; apply D.all; apply D.all; apply D.all
  apply D.imp; apply D.Get; apply D.imp; apply D.Get; apply cheapLevelD

theorem cheap_list (Z : ZF X) (mu n c w d H : X) (gs : Graph s m) :
    ∃! t, CheapList s t mu n c w d H := by
  obtain ⟨t,gt,p⟩ := Grouped.build Z m (fun e => ∀ E, Get (e (par s)) (e fstV) E →
    ∀ x, x ∈ₘ e sndV ↔ x ∈ₘ e (par H) ∧ Cheap (e (par mu)) E x (e (par n))
      (e (par c)) (e (par w)) (e (par d)))
    (by apply D.all; apply D.imp; apply D.Get; apply D.all; apply D.iff
        apply D.atom; apply D.conj; apply D.atom; apply cheapD)
    (by intro i h
        obtain ⟨E,f⟩ := gs.2.1 _ h
        obtain ⟨a,k⟩ := Z.cut H (fun e => Cheap (e (param mu)) (e (param E)) (e arg)
          (e (param n)) (e (param c)) (e (param w)) (e (param d))) (by apply cheapD)
        exact ⟨a,fun _ l => gs.2.2 _ _ _ f l ▸ k,
          fun _ r => Z.ext fun x => (r _ f x).trans (k x).symm⟩)
  change ∀ i a, Get t i a → ∀ E, Get s i E → ∀ x, x ∈ₘ a ↔ x ∈ₘ H ∧ Cheap mu E x n c w d at p
  refine ⟨t,⟨m,gs,gt,fun i E a q r => p _ _ r _ q⟩,?_⟩
  rintro t' ⟨m',g',h',l⟩
  obtain rfl := g'.dom_eq Z gs
  refine Z.mapExt h' gt ?_
  intro i hi a v r q
  obtain ⟨E,f⟩ := gs.2.1 _ hi
  exact Z.ext fun x => (l _ _ _ f r x).trans (p _ _ q _ f x).symm

theorem cheap_level (Z : ZF X) (mu n c d H : X) (gf : Graph f w)
    (e : ∀ k s, Get f k s → ∃ m, Graph s m) : ∃! g, CheapLevel f g mu n c w d H := by
  obtain ⟨g,hg,p⟩ := Grouped.build Z w (fun v => ∀ s, Get (v (par f)) (v fstV) s →
    CheapList s (v sndV) (v (par mu)) (v (par n)) (v (par c)) (v (par w)) (v (par d)) (v (par H)))
    (by apply D.all; apply D.imp; apply D.Get; apply cheapListD)
    (by intro i iw
        obtain ⟨s,l⟩ := gf.2.1 _ iw
        obtain ⟨_,gs⟩ := e _ _ l
        obtain ⟨t,p,u⟩ := cheap_list Z mu n c w d H gs
        exact ⟨t,fun _ r => gf.2.2 _ _ _ l r ▸ p,fun _ q => u _ (q _ l)⟩)
  change ∀ k t, Get g k t → ∀ s, Get f k s → CheapList s t mu n c w d H at p
  refine ⟨g,⟨hg,fun _ _ _ l r => p _ _ r _ l⟩,?_⟩
  rintro y ⟨gy,r⟩
  refine Z.mapExt gy hg ?_
  intro i iw a b u v
  obtain ⟨s,l⟩ := gf.2.1 _ iw
  obtain ⟨_,gs⟩ := e _ _ l
  exact (cheap_list Z mu n c w d H gs).unique (r _ _ _ l u) (p _ _ v _ l)

#print axioms cheap_level
end IU892Transfer
