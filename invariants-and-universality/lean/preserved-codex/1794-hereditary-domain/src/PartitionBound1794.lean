import PowerComparison1794

/-! Choose one condition in the original generic below which the old
condition code of a new function is total on dense sets and single-valued. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {t f : Obj.{u}} {p q : P}

def Mark (C R t x y p : Obj.{u}) :=
  ∃ q ∈ C, pairSet p q ∈ R ∧ tag3 x y q ∈ t

def Bad (a b C R t p : Obj.{u}) :=
  ∃ x ∈ a, (¬∃ y ∈ b, ∃ q ∈ C, pairSet q p ∈ R ∧ Mark C R t x y q) ∨
    ∃ y ∈ b, ∃ z ∈ b, Mark C R t x y p ∧ Mark C R t x z p ∧ ¬y.Equiv z

theorem Mark.down (o : OrderCode C R k) (h : Mark C R t x y (k p)) (le : q ≤ p) :
    Mark C R t x y (k q) := by
  obtain ⟨v,hv,hp,he⟩ := h
  obtain ⟨s,es⟩ := (o.carrier _).mp hv
  have ps := (o.order p s).mp ((PSet.Mem.congr_left (pairSet_congr (.refl _) es)).mp hp)
  exact ⟨_,o.inside s,(o.order q s).mpr (le.trans ps),
    (PSet.Mem.congr_left (pairSet_congr (.refl _) es)).mp he⟩

structure Below (a b C R g t f : Obj.{u}) (k : P → Obj.{u}) (p : P) : Prop where
  hit : k p ∈ g
  read : ∀ x ∈ a, ∀ y ∈ b, pairSet x y ∈ f ↔ ∃ q, k q ∈ g ∧ Mark C R t x y (k q)
  dense : ∀ x ∈ a, ∀ q ≤ p, ∃ y ∈ b, ∃ r ≤ q, Mark C R t x y (k r)
  unique : ∀ x ∈ a, ∀ q ≤ p, ∀ y ∈ b, ∀ z ∈ b,
    Mark C R t x y (k q) → Mark C R t x z (k q) → y.Equiv z

namespace Context
variable (l : Context V C R g e k)
include l

set_option maxHeartbeats 1300000 in
theorem below_function (c : Collection V) (ha : a ∈ V) (hb : b ∈ V)
    (hf : f ∈ byNames V C g) (fn : SetFunction a b f) :
    ∃ t ∈ V, ∃ p, Below a b C R g t f k p := by
  obtain ⟨d,hd,cart⟩ := l.d.product ha hb
  have hc := l.c
  have hr := l.r
  obtain ⟨D,hD,pr⟩ := l.d.product hd hc
  obtain ⟨t,ht,_,dt⟩ := l.capture c hd hD pr hf
  have read (x) (hx : x ∈ a) (y) (hy : y ∈ b) :
      pairSet x y ∈ f ↔ ∃ q, k q ∈ g ∧ Mark C R t x y (k q) := by
    rw [dt _ ((cart _).mpr ⟨_,hx,_,hy,.refl _⟩)]
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨q,eq⟩ := (l.o.carrier _).mp (PSet.subset_iff.mp l.gen.1 hw)
      exact ⟨_,(PSet.Mem.congr_left eq).mp hw,_,l.o.inside q,(l.o.order _ _).mpr le_rfl,
        (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp h⟩
    · rintro ⟨q,hq,_,hw,le,h⟩
      exact ⟨_,l.gen.2.2.1 _ hq _ hw le,h⟩
  have fm : Formula V (Bad a b C R t) := by unfold Bad Mark tag3; ground_formula
  rcases l.decide _ fm with ⟨p,hp,x,hx,h|⟨y,hy,z,hz,h₁,h₂,u⟩⟩|⟨p,hp,h⟩
  · obtain ⟨y,hy,he⟩ := (fn.2 x hx).1
    obtain ⟨q,hq,m⟩ := (read _ hx _ hy).mp he
    obtain ⟨s,_,sp,sq⟩ := l.directed hp hq
    exact (h ⟨_,hy,_,l.o.inside _,(l.o.order s p).mpr sp,m.down l.o sq⟩).elim
  · exact (u ((fn.2 x hx).2 _ hy _ hz ((read _ hx _ hy).mpr ⟨_,hp,h₁⟩)
      ((read _ hx _ hz).mpr ⟨_,hp,h₂⟩))).elim
  refine ⟨_,ht,p,hp,read,?_,?_⟩
  · intro x hx q hq
    have ex : ∃ y ∈ b, ∃ r ∈ C, pairSet r (k q) ∈ R ∧ Mark C R t x y r := by
      by_contra hn
      exact h q hq ⟨_,hx,.inl hn⟩
    obtain ⟨y,hy,r,hr',le,v,hv,rv,m⟩ := ex
    obtain ⟨s,es⟩ := (l.o.carrier _).mp hr'
    exact ⟨_,hy,s,(l.o.order _ _).mp ((PSet.Mem.congr_left
      (pairSet_congr es (.refl _))).mp le),_,hv,
      (PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp rv,m⟩
  · intro x hx q hq y hy z hz h₁ h₂
    by_contra hn
    exact h q hq ⟨_,hx,.inr ⟨_,hy,_,hz,h₁,h₂,hn⟩⟩

end Context

end IU1794.Extension.Internal.Ordinary.Total
end
