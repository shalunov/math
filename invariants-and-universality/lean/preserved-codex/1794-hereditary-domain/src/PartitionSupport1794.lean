import PartitionBound1794

/-! Complete the partial decision outside the chosen condition with a fixed
old color. All the resulting supports form one set of the ordinary ground. -/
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

def Fill (C R t v w x y q : Obj.{u}) :=
  (pairSet q v ∈ R ∧ Mark C R t x y q) ∨
    (y.Equiv w ∧ ¬∃ r ∈ C, pairSet r v ∈ R ∧ pairSet r q ∈ R)

structure Decision (a b g t f : Obj.{u}) (k : P → Obj.{u}) : Prop where
  read : ∀ x ∈ a, ∀ y ∈ b, pairSet x y ∈ f ↔ ∃ q, k q ∈ g ∧ tag3 x y (k q) ∈ t
  down : ∀ x ∈ a, ∀ y ∈ b, ∀ p q : P, q ≤ p → tag3 x y (k p) ∈ t → tag3 x y (k q) ∈ t
  dense : ∀ x ∈ a, ∀ q : P, ∃ y ∈ b, ∃ r ≤ q, tag3 x y (k r) ∈ t
  unique : ∀ x ∈ a, ∀ q : P, ∀ y ∈ b, ∀ z ∈ b,
    tag3 x y (k q) ∈ t → tag3 x z (k q) ∈ t → y.Equiv z

theorem fill_iff (o : OrderCode C R k) (w : Obj.{u}) :
    Fill C R t (k p) w x y (k q) ↔
      (q ≤ p ∧ Mark C R t x y (k q)) ∨ (y.Equiv w ∧ ¬∃ s, s ≤ p ∧ s ≤ q) := by
  unfold Fill
  rw [o.order]
  refine or_congr_right (and_congr_right fun _ => not_congr ?_)
  constructor
  · rintro ⟨u,hu,ep,eq⟩
    obtain ⟨s,es⟩ := (o.carrier _).mp hu
    exact ⟨s,(o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp ep),
      (o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp eq)⟩
  · exact fun ⟨s,sp,sq⟩ => ⟨_,o.inside s,(o.order _ _).mpr sp,(o.order _ _).mpr sq⟩

set_option maxHeartbeats 1700000 in
theorem Context.decision (l : Context V C R g e k) (c : Collection V)
    (ha : a ∈ V) (hb : b ∈ V) {w : Obj.{u}} (hw : w ∈ b)
    (hf : f ∈ byNames V C g) (fn : SetFunction a b f) :
    ∃ u ∈ V, Decision a b g u f k := by
  obtain ⟨t,ht,p,h⟩ := l.below_function c ha hb hf fn
  obtain ⟨D,hd,cart⟩ := l.d.product ha hb
  have hc := l.c
  have hr := l.r
  have hp := l.d.trans hc (l.o.inside p)
  have hw' := l.d.trans hb hw
  obtain ⟨Z,hz,prod⟩ := l.d.product hd hc
  have fm : Formula V (fun z : Obj.{u} => ∃ x ∈ a, ∃ y ∈ b, ∃ q ∈ C,
      z.Equiv (tag3 x y q) ∧ Fill C R t (k p) w x y q) := by
    unfold tag3 Fill Mark tag3
    ground_formula
  obtain ⟨u,hu,du⟩ := l.d.sep hz _ fm
  have eq (x) (hx : x ∈ a) (y) (hy : y ∈ b) (q : P) :
      tag3 x y (k q) ∈ u ↔
      (q ≤ p ∧ Mark C R t x y (k q)) ∨ (y.Equiv w ∧ ¬∃ s, s ≤ p ∧ s ≤ q) := by
    rw [← fill_iff l.o]
    constructor
    · intro h'
      obtain ⟨x',_,y',_,q',_,e',m⟩ := ((du _).mp h').2
      obtain ⟨ez,eq⟩ := groundPair_inj e'
      obtain ⟨ex,ey⟩ := groundPair_inj ez
      have ey' : y.Equiv w ↔ y'.Equiv w :=
        ⟨fun h => ey.symm.trans h,fun h => ey.trans h⟩
      simpa only [Fill,Mark,tag3,PSet.Mem.congr_left (pairSet_congr eq (.refl _)),
        PSet.Mem.congr_left (pairSet_congr (.refl _) eq),
        PSet.Mem.congr_left (pairSet_congr (pairSet_congr ex ey) (.refl _)),ey'] using m
    · exact fun h' => (du _).mpr ⟨(prod _).mpr ⟨_,(cart _).mpr ⟨_,hx,_,hy,.refl _⟩,
        _,l.o.inside q,.refl _⟩,_,hx,_,hy,_,l.o.inside q,.refl _,h'⟩
  refine ⟨_,hu,?_,?_,?_,?_⟩
  · intro x hx y hy
    rw [h.read _ hx _ hy]
    constructor
    · rintro ⟨q,hq,m⟩
      obtain ⟨s,hs,sp,sq⟩ := l.directed h.hit hq
      exact ⟨_,hs,(eq _ hx _ hy s).mpr (.inl ⟨sp,m.down l.o sq⟩)⟩
    · rintro ⟨q,hq,m⟩
      rcases (eq _ hx _ hy q).mp m with m|m
      · exact ⟨_,hq,m.2⟩
      obtain ⟨s,_,sp,sq⟩ := l.directed h.hit hq
      exact (m.2 ⟨_,sp,sq⟩).elim
  · intro x hx y hy i j ji
    rw [eq _ hx _ hy,eq _ hx _ hy]
    exact Or.imp (fun h => ⟨ji.trans h.1,h.2.down l.o ji⟩)
      (fun h => ⟨h.1,fun ⟨s,sp,sj⟩ => h.2 ⟨_,sp,sj.trans ji⟩⟩)
  · intro x hx q
    by_cases he : ∃ s, s ≤ p ∧ s ≤ q
    · obtain ⟨s,sp,sq⟩ := he
      obtain ⟨y,hy,r,rs,m⟩ := h.dense _ hx s sp
      exact ⟨_,hy,_,rs.trans sq,(eq _ hx _ hy r).mpr (.inl ⟨rs.trans sp,m⟩)⟩
    · exact ⟨_,hw,q,le_rfl,(eq _ hx _ hw q).mpr (.inr ⟨.refl _,he⟩)⟩
  · intro x hx q y hy z hz m n
    rcases (eq _ hx _ hy q).mp m with u|u <;> rcases (eq _ hx _ hz q).mp n with v|v
    · exact h.unique _ hx _ u.1 _ hy _ hz u.2 v.2
    · exact (v.2 ⟨q,u.1,le_rfl⟩).elim
    · exact (u.2 ⟨q,v.1,le_rfl⟩).elim
    · exact u.1.trans v.1.symm

end IU1794.Extension.Internal.Ordinary.Total
end
