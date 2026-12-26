import IU4101Fibers
import IU4103Types
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- The lower, attained half of the raw interval theorem, on the
transported prefix family. There is no family of chosen prefixes. -/
def Attained (Q P a : V) :=
  ∀ u v d, le u v → le v a → tail u v d →
    ∃ A, AtCut Q P a u A ∧ emb (row Q d) (cls (el A) (meet P v))

theorem inhabitedTop (H : ZF V) {Q P a : V} (ha : ord a)
    (lo : Attained Q P a) : ∃ x, row Q a x := by
  obtain ⟨d,h⟩ := tailExists H a ha
  obtain ⟨_,⟨x,hx,_⟩,_⟩ := lo a a d (.inr rfl) (.inr rfl) h
  exact ⟨x,hx⟩

theorem inhabitedCodes (H : ZF V) {w a L C E Q P : V} (hw : omega w)
    (tw : tower w a L C E Q) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a) : Occupied C a := by
  intro i ia pi
  obtain ⟨x,hx⟩ := inhabitedTop H ha lo
  obtain ⟨p,g,_⟩ := project H hw tw ha ia G ⟨x,hx⟩
  obtain ⟨y,k⟩ := total g hx
  rcases ((tw.2.2.2 i ia).2.2 y).mp (typed g k).2 with l|⟨_,b,hb,_⟩
  · exact (pi l.1).elim
  · exact ⟨b,hb⟩

theorem emptyBelow (H : ZF V) {z b : V} (vz : void z) (ob : ord b)
    (pb : ¬ void b) : z ∈ b := by
  obtain ⟨y,m,k⟩ := H.2.1 b pb
  have e : z = y := ext H fun x => ⟨fun h => (vz x h).elim,
    fun h => (k x h (ob.1 y m x h)).elim⟩
  exact e.symm ▸ m

theorem lowerCut (H : ZF V) {w Q P a j : V} (hw : omega w)
    (ha : ord a) (ja : le j a) (lo : Attained Q P a) :
    emb (row Q j) (AtCut Q P a j) := by
  obtain ⟨z,_,vz⟩ := hw.1.1
  have zj : le z j := by
    by_cases e : void j
    · exact .inr (ext H fun x => ⟨fun h => (vz x h).elim,fun h => (e x h).elim⟩)
    · exact .inl (emptyBelow H vz (leOrd ha ja) e)
  obtain ⟨A,⟨x,_,cl⟩,m⟩ := lo z j j zj ja (baseTail H vz j (leOrd ha ja))
  have eq : el A = row Q a := funext fun y => propext ((cl y).trans
    ⟨And.left,fun h => ⟨h,fun i k => (vz i k).elim⟩⟩)
  rw [eq] at m
  exact m

theorem lowerTail (H : ZF V) {Q P a j d : V} (G : PrefixGeometry Q a P)
    (ja : le j a) (lo : Attained Q P a) (td : tail j a d) :
    ∃ A, AtCut Q P a j A ∧ emb (row Q d) (el A) := by
  obtain ⟨A,cl,m⟩ := lo j a d ja (.inr rfl) td
  refine ⟨A,cl,compose H m ?_⟩
  obtain ⟨_,_,c⟩ := cl

  have singleton (B : V) (b : cls (el A) (meet P a) B) :
      ∃ x, x ∈ A ∧ ∀ y, y ∈ B ↔ y = x := by
    obtain ⟨x,hx,k⟩ := b
    have rx := ((c x).mp hx).1
    refine ⟨x,hx,fun y => (k y).trans ⟨fun h => (G.top x y rx
      (((c y).mp h.1).1) h.2).symm,?_⟩⟩
    rintro rfl
    exact ⟨hx,fun i hi => G.refl i hi y rx⟩
  obtain ⟨D,hD⟩ := H.2.2.2.2.2.1 A
  obtain ⟨t,ht⟩ := sep H D (fun B => ∃ x, x ∈ A ∧ two B x x)
    (ex (both (.mem 0 2) (twoF 1 0 0))) (fun _ => A)
    (by intro; simp only [exS,andS,twoS,sat,push])
  have dom : internal (cls (el A) (meet P a)) := by
    refine ⟨t,fun B => (ht B).trans ⟨?_,?_⟩⟩
    · rintro ⟨_,x,hx,k⟩
      have rx := ((c x).mp hx).1
      refine ⟨x,hx,fun y => (k y).trans ⟨?_,fun h =>
        .inl (G.top x y rx (((c y).mp h.1).1) h.2).symm⟩⟩
      intro h
      have e : y = x := h.elim id id
      subst y
      exact ⟨hx,fun i hi => G.refl i hi x rx⟩
    · intro b
      obtain ⟨x,hx,k⟩ := singleton B b
      exact ⟨(hD B).mpr (fun y h => ((k y).mp h).symm ▸ hx),x,hx,
        fun y => (k y).trans ⟨Or.inl,fun h => h.elim id id⟩⟩
  obtain ⟨r,gr,er⟩ := makeGraph (B := el A) H dom (fun B y => y ∈ B)
    (ex (both (pairF 1 2 0) (.mem 0 2))) (fun _ => A)
    (by intros; simp only [exS,andS,pairS,sat,push])
    (by rintro B y ⟨_,_,k⟩ h; exact ((k y).mp h).1)
    (fun B h => by obtain ⟨x,_,k⟩ := singleton B h; exact ⟨x,k⟩)
  refine ⟨r,gr,?_⟩
  intro B D' y l k
  obtain ⟨x,_,u⟩ := singleton B (typed gr l).1
  obtain ⟨x',_,v⟩ := singleton D' (typed gr k).1
  have yx := (u y).mp ((er B y).mp l).2
  have yx' := (v y).mp ((er D' y).mp k).2
  subst x x'
  exact ext H fun z => (u z).trans (v z).symm

/-- The printed t = min {j ≤ a | j + b > a}, in the equivalent
interval convention d_a(j) < b from the cut formula. -/
def Threshold (a b t : V) := le t a ∧ (∃ d, tail t a d ∧ d ∈ b) ∧
  ∀ j, j ∈ t → ∀ d, tail j a d → le b d

theorem thresholdExists (H : ZF V) {a b : V} (ha : ord a) (ob : ord b)
    (pb : ¬ void b) : ∃ t, Threshold a b t := by
  obtain ⟨s,os,m,_⟩ := commonOrd H ha ha
  let P := fun i : V => le i a ∧ ∃ d, tail i a d ∧ d ∈ b
  obtain ⟨K,h⟩ := sep H s P
    (both (alt (.mem 0 1) (.eq 0 1)) (ex (both (tailF 1 2 0) (.mem 0 3))))
    (push a fun _ => b) (by intro; simp only [P,le,andS,orS,exS,sat,tailS,push])
  obtain ⟨d,td⟩ := tailExists H a ha
  have db := emptyBelow H (reverseTail (fun _ k => k) td) ob pb
  have ak := (h a).mpr ⟨m,.inr rfl,d,td,db⟩
  obtain ⟨t,tk,min'⟩ := H.2.1 K (fun v => v a ak)
  obtain ⟨_,ta,l⟩ := (h t).mp tk
  refine ⟨t,ta,l,?_⟩
  intro j jt e te
  have ja := subOfLe ha ta j jt
  rcases compareOrd H ob te.1 with k|k
  · exact k
  · have js : j ∈ s := os.1 _ m _ ja
    exact (min' j jt ((h j).mpr ⟨js,.inl ja,e,te,k⟩)).elim
end IU4101
