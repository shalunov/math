import IU4102

/-! Formula constructors and two instances of the internal set schemes for §4.10.3. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102
universe u
variable {V : Type u} [Membership V V]

theorem ext (H : ZF V) {a b : V} (h : ∀ x : V, x ∈ a ↔ x ∈ b) : a = b := H.1 a b h

theorem pairExists (H : ZF V) (x y : V) : ∃ p, pair p x y := by
  have twoEx := H.2.2.2.1
  obtain ⟨a,ha⟩ := twoEx x x
  obtain ⟨b,hb⟩ := twoEx x y
  obtain ⟨c,hc⟩ := twoEx a b
  exact ⟨c,a,b,ha,hb,hc⟩

theorem pairEq (H : ZF V) {p q x y : V} (h : pair p x y) (k : pair q x y) :
    p = q := by
  obtain ⟨a,b,A,B,C⟩ := h
  obtain ⟨c,d,D,E,G⟩ := k
  have ac := ext H fun z => (A z).trans (D z).symm
  have bd := ext H fun z => (B z).trans (E z).symm
  subst c d
  exact ext H fun z => (C z).trans (G z).symm

theorem pairInj {p x y z t : V} (h : pair p x y) (k : pair p z t) :
    x = z ∧ y = t := by
  obtain ⟨a,b,A,B,C⟩ := h
  obtain ⟨c,d,D,E,G⟩ := k
  have xz : x = z := by
    have za : z ∈ a := by
      rcases (G a).mp ((C a).mpr (.inl rfl)) with e|e
      · exact e.symm ▸ (D z).mpr (.inl rfl)
      · exact e.symm ▸ (E z).mpr (.inl rfl)
    exact ((A z).mp za).elim Eq.symm Eq.symm
  subst z
  refine ⟨rfl,?_⟩
  have yt : y = x ∨ y = t := by
    have yb := (B y).mpr (.inr rfl)
    rcases (G b).mp ((C b).mpr (.inr rfl)) with e|e
    · exact .inl (((D y).mp (e ▸ yb)).elim id id)
    · exact (E y).mp (e ▸ yb)
  rcases yt with e|e
  · have td := (E t).mpr (.inr rfl)
    rcases (C d).mp ((G d).mpr (.inr rfl)) with g|g
    · exact e.trans (((A t).mp (g ▸ td)).elim id id).symm
    · exact ((B t).mp (g ▸ td)).elim (fun j => e.trans j.symm) Eq.symm
  · exact e

theorem typed {f x y : V} {A B : V → Prop} (g : graph f A B) (v : val f x y) :
    A x ∧ B y := by
  obtain ⟨p,h,pair₁⟩ := v
  obtain ⟨s,t,hs,ht,pair₂⟩ := g.1 p h
  obtain ⟨rfl,rfl⟩ := pairInj pair₁ pair₂
  exact ⟨hs,ht⟩

theorem unique {f x y z : V} {A B : V → Prop} (g : graph f A B)
    (v : val f x y) (w : val f x z) : y = z := by
  obtain ⟨r,h⟩ := g.2 x (typed g v).1
  exact ((h y).mp v).trans ((h z).mp w).symm

theorem total {f x : V} {A B : V → Prop} (g : graph f A B) (h : A x) :
    ∃ y, val f x y := by
  obtain ⟨r,k⟩ := g.2 x h
  exact ⟨r,(k r).mpr rfl⟩

namespace Form
def both (p q : F) : F := .imp (.imp p (.imp q .bot)) .bot
def alt (p q : F) : F := .imp (.imp p .bot) q
def iffF (p q : F) : F := both (.imp p q) (.imp q p)
def ex (p : F) : F := .imp (.all (.imp p .bot)) .bot

theorem andS (s : Nat → V) (p q : F) :
    sat (both p q) s ↔ sat p s ∧ sat q s := by
  simp only [both,sat]
  exact ⟨fun h => ⟨Classical.byContradiction fun e => h fun a _ => e a,
                  Classical.byContradiction fun e => h fun _ b => e b⟩,
    fun h e => e h.1 h.2⟩

theorem orS (s : Nat → V) (p q : F) :
    sat (alt p q) s ↔ sat p s ∨ sat q s := by
  simp only [alt,sat]
  exact ⟨fun h => (Classical.em _).elim Or.inl (fun e => Or.inr (h e)),
    fun h e => h.elim (fun a => (e a).elim) id⟩

theorem iffS (s : Nat → V) (p q : F) :
    sat (iffF p q) s ↔ (sat p s ↔ sat q s) := by
  simp only [iffF,andS,sat]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem exS (s : Nat → V) (p : F) :
    sat (ex p) s ↔ ∃ x, sat p (push x s) := by
  simp only [ex,sat]
  exact ⟨fun h => Classical.byContradiction fun e => h fun x k => e ⟨x,k⟩,
    fun ⟨x,k⟩ e => e x k⟩

def twoF (a x y : Nat) : F :=
  .all (iffF (.mem 0 (a+1)) (alt (.eq 0 (x+1)) (.eq 0 (y+1))))
def pairF (p x y : Nat) : F :=
  ex (ex (both (twoF 1 (x+2) (x+2)) (both (twoF 0 (x+2) (y+2)) (twoF (p+2) 1 0))))
def valF (f x y : Nat) : F := ex (both (.mem 0 (f+1)) (pairF 0 (x+1) (y+1)))
def relF (f i x y : Nat) : F :=
  ex (both (valF (f+1) (i+1) 0) (valF 0 (x+1) (y+1)))
def meetF (P v x y : Nat) : F :=
  .all (.imp (.mem 0 (v+1)) (relF (P+1) 0 (x+1) (y+1)))

theorem twoS (s : Nat → V) (a x y : Nat) :
    sat (twoF a x y) s ↔ two (s a) (s x) (s y) := by
  simp only [twoF,two,iffS,orS,sat,push]

theorem pairS (s : Nat → V) (p x y : Nat) :
    sat (pairF p x y) s ↔ pair (s p) (s x) (s y) := by
  simp only [pairF,pair,exS,andS,twoS,push]

theorem valS (s : Nat → V) (f x y : Nat) :
    sat (valF f x y) s ↔ val (s f) (s x) (s y) := by
  simp only [valF,val,exS,andS,pairS,sat,push]

theorem relS (s : Nat → V) (f i x y : Nat) :
    sat (relF f i x y) s ↔ rel (s f) (s i) (s x) (s y) := by
  simp only [relF,rel,exS,andS,valS,push]

theorem meetS (s : Nat → V) (P v x y : Nat) :
    sat (meetF P v x y) s ↔ meet (s P) (s v) (s x) (s y) := by
  simp only [meetF,meet,relS,sat,push]
end Form
end IU4103
