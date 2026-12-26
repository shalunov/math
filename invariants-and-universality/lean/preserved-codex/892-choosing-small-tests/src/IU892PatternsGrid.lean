import IU892Patterns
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

theorem pattern_word (hb : Binary b) (nw : n ∈ₘ w) (hF : Graph F w) (y : X) :
    ∃ r, MapTo r n b ∧ Pattern r y F n (1 : N B).v := by
  let z := (0 : N B).v
  let o := (1 : N B).v
  obtain ⟨r,h,e⟩ := Z.makeMap n b (fun e => ∃ a, Get (e (par F)) (e fstV) a ∧
    ((e (par y) ∈ₘ a ∧ e sndV = e (par o)) ∨ (¬ e (par y) ∈ₘ a ∧ e sndV = e (par z))))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.disj; apply D.conj; apply D.atom
        apply D.eq; apply D.conj; apply D.neg; apply D.atom; apply D.eq) (by
      intro i l
      obtain ⟨a,t⟩ := hF.2.1 i (hw.closed Z nw _ l)
      by_cases p : y ∈ₘ a
      · refine ⟨o,⟨(binary_cases Z hw hb _).mpr (.inr rfl),a,t,.inl ⟨p,rfl⟩⟩,?_⟩
        rintro x ⟨_,a',u,k⟩
        obtain rfl := hF.2.2 _ _ _ u t
        exact (k.resolve_right (fun q => q.1 p)).2
      refine ⟨z,⟨(binary_cases Z hw hb _).mpr (.inl rfl),a,t,.inr ⟨p,rfl⟩⟩,?_⟩
      rintro x ⟨_,a',u,k⟩
      obtain rfl := hF.2.2 _ _ _ u t
      exact (k.resolve_left (fun q => p q.1)).2)
  change ∀ i v, Get r i v → ∃ a, Get F i a ∧ ((y ∈ₘ a ∧ v = o) ∨ (¬ y ∈ₘ a ∧ v = z)) at e
  refine ⟨r,h,fun i a l u => ?_⟩
  obtain ⟨v,g⟩ := h.total l
  obtain ⟨a',k,t⟩ := e _ _ g
  obtain rfl := hF.2.2 _ _ _ k u
  rcases t with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact iff_of_true p g
  refine iff_of_false p fun q => ?_
  have he : (0 : N B) = 1 := IU823FO.N.ext (h.single g q)
  have pos : (0 : N B) < 1 := IU823FO.next _
  rw [← he] at pos
  exact IU823FO.ir _ pos

theorem pattern_ext (hb : Binary b) (nw : n ∈ₘ w) (hF : Graph F w)
    (u : MapTo x n b) (v : MapTo y n b)
    (p : Pattern x z F n (1 : N B).v) (q : Pattern y z F n (1 : N B).v) : x = y := by
  refine Z.mapExt u.1 v.1 ?_
  intro i l r s t g
  obtain ⟨a,e⟩ := hF.2.1 i (hw.closed Z nw _ l)
  have eq := (p _ _ l e).symm.trans (q _ _ l e)
  rcases (binary_cases Z hw hb _).mp (u.range t) with rfl|rfl
  · rcases (binary_cases Z hw hb _).mp (v.range g) with rfl|rfl
    · rfl
    exact u.single t (eq.mpr g)
  exact v.single (eq.mp t) g

theorem pattern_partition (hb : Binary b) (nw : n ∈ₘ w) (hF : Graph F w)
    (hT : PowerOf T n b) (bor : ∀ i a, Get F i a → BorelSet a c w) :
    ∃ G, Graph G T ∧ SeparatedRows G ∧ ∀ i a, Get G i a →
      BorelSet a c w ∧ Cell a i F n c (1 : N B).v := by
  let o := (1 : N B).v
  obtain ⟨G,hG,g⟩ := Grouped.build Z T (fun e =>
    ∀ x, x ∈ₘ e sndV ↔ x ∈ₘ e (par c) ∧ Pattern (e fstV) x (e (par F)) (e (par n)) (e (par o)))
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply patternD)
    (by intro i _
        obtain ⟨a,h⟩ := Z.cut c (fun e => Pattern (e (param i)) (e arg)
          (e (param F)) (e (param n)) (e (param o))) (by apply patternD)
        exact ⟨a,h,fun _ h' => Z.ext fun y => (h' y).trans (h y).symm⟩)
  change ∀ i a, Get G i a → Cell a i F n c o at g
  refine ⟨G,hG,?_,fun i a p => ⟨cell_borel Z hw nw hF bor (g _ _ p),g _ _ p⟩⟩
  intro i j a b u v ne x xa xb
  exact ne (pattern_ext Z hw hb nw hF ((hT _).mp (hG.domain u))
    ((hT _).mp (hG.domain v)) (((g _ _ u) x).mp xa).2 (((g _ _ v) x).mp xb).2)

#print axioms pattern_partition
end IU892Transfer
