import IU892MonotoneTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c mu P n m x A : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

def FromLevel (A j p q x n y k c w : X) := ∃ r, Child r x n y c ∧
  ∀ l, l ∈ₘ w → (k = l ∨ k ∈ₘ l) → ∃ s, ListAt A j l s ∧ Above s r p q w

theorem fromLevelD {α : Type*} (A j p q x n y k c w : α) :
    D fun e : α → X => FromLevel (e A) (e j) (e p) (e q) (e x) (e n) (e y) (e k) (e c) (e w) := by
  unfold FromLevel
  apply D.ex; apply D.conj; apply D.Child; apply D.all; apply D.imp; apply D.atom
  apply D.imp; apply D.disj; apply D.eq; apply D.atom; apply D.ex; apply D.conj
  apply D.ListAt; apply D.Above

include Z hw in
theorem tails (A j p q x n c : X) :
    ∃ F, Graph F w ∧ Increasing F ∧ ∀ k a, Get F k a →
      ∀ y, y ∈ₘ a ↔ y ∈ₘ c ∧ FromLevel A j p q x n y k c w := by
  obtain ⟨F,hF,r⟩ := Grouped.build Z w (fun e => ∀ y, y ∈ₘ e sndV ↔ y ∈ₘ e (par c) ∧
    FromLevel (e (par A)) (e (par j)) (e (par p)) (e (par q)) (e (par x))
      (e (par n)) y (e fstV) (e (par c)) (e (par w)))
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply fromLevelD)
    (by intro k _
        obtain ⟨a,h⟩ := Z.cut c (fun e => FromLevel (e (param A)) (e (param j))
          (e (param p)) (e (param q)) (e (param x)) (e (param n)) (e arg)
          (e (param k)) (e (param c)) (e (param w))) (by apply fromLevelD)
        exact ⟨a,h,fun _ t => Z.ext fun y => (t y).trans (h y).symm⟩)
  change ∀ k a, Get F k a → ∀ y, y ∈ₘ a ↔ y ∈ₘ c ∧ FromLevel A j p q x n y k c w at r
  refine ⟨F,hF,?_,r⟩
  intro k l a b kl e g y ya
  obtain ⟨yc,z,t,h⟩ := (r _ _ e y).mp ya
  refine (r _ _ g y).mpr ⟨yc,z,t,fun i iw m => h i iw (.inr ?_)⟩
  rcases m with rfl|li
  · exact kl
  exact hw.transitive Z iw _ li k kl

include Z hw hm in
theorem prob_tag : ¬ EmptySet mu := by
  intro z
  obtain ⟨_,_,_,_,_,h,_⟩ := hm
  obtain ⟨r,⟨v,_,g⟩,_⟩ := h _ _ (rat Z hw 0 1 (IU823FO.next (0 : IU823FO.N B)))
    (IU823FO.next (0 : IU823FO.N B))
  exact z v g

include Z hw ad hc hm in
theorem measure_fraction_tail (hP : Prefix P m c w) (s : Succ m n) (last : Get P n mu)
    (lim : Limiting P m A c w) :
    ∃ D, Large P n D c w ∧ ∀ x, MapTo x n c → x ∈ₘ D →
      ∀ j p q d, j ∈ₘ w → RatCode p q w → p ∈ₘ q → d ∈ₘ w →
      ∃ k b, k ∈ₘ w ∧ BorelSet b c w ∧ Budget mu b d ∧
        ∀ y, y ∈ₘ c → ¬ y ∈ₘ b → FromLevel A j p q x n y k c w := by
  obtain ⟨G,hG,read⟩ := lim
  obtain ⟨D,st⟩ := Z.lastStep P G n c w
  have nw := hw.closed Z hP.1 n (BM.succ_hit s)
  refine ⟨D,(large_succ Z hw nw s st).mp hG,fun x hx xd j p q d jw r lt dw => ?_⟩
  obtain ⟨q',e,g,miss,small⟩ := (st x hx).mp xd
  obtain rfl := hP.2.1.2.2 _ _ _ g last
  have o := (small.resolve_left (fun t => prob_tag Z hw hm t.1)).2
  obtain ⟨F,f,inc,ev⟩ := tails Z hw A j p q x n c
  obtain ⟨k,b,kw,bb,bud,h⟩ := monotone_tail Z hw ad hc hm f inc
    (fun _ _ m _ t => ((ev _ _ m _).mp t).1) o (by
      intro y yc ye
      have hit : ∃ z, Child z x n y c ∧ z ∈ₘ G := by
        by_contra no
        exact ye ((miss y).mpr ⟨yc,no⟩)
      obtain ⟨z,cz,zg⟩ := hit
      obtain ⟨i,si,mi,_⟩ := id cz
      obtain rfl := BM.succ_eq Z si s
      obtain ⟨l,lw,t⟩ := (read z mi).mp zg j p q jw r lt
      obtain ⟨a,v⟩ := f.2.1 _ lw
      exact ⟨l,a,v,(ev l a v y).mpr ⟨yc,z,cz,t⟩⟩) dw
  obtain ⟨a,u⟩ := f.2.1 _ kw
  exact ⟨k,b,kw,bb,bud,fun y yc yb => ((ev _ _ u y).mp (h y yc yb k a (.inl rfl) u)).2⟩

#check measure_fraction_tail
#print axioms measure_fraction_tail
end IU892Transfer
