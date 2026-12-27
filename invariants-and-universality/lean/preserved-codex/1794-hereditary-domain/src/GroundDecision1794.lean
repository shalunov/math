import ConditionSupport1794

/-! Meet only ground sets. The external Boolean completion need not have
a filter meeting every externally dense set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {S T : Obj.{u}} {m n : Name B}

structure Context (V C R g : Obj.{u}) (e : Presentation P B) (k : P → Obj.{u}) : Prop where
  d : Ground V
  c : C ∈ V
  r : R ∈ V
  o : OrderCode C R k
  ref : Reflects e
  gen : SetGeneric V C R g

structure Bound (V C R g : Obj.{u}) (e : Presentation P B) (k : P → Obj.{u})
    (T S : Obj.{u}) : Prop extends Context V C R g e k where
  t : T ∈ V
  tr : Trans T
  s : S ∈ V
  fixed : Fixed T C R S

namespace Context
variable (l : Context V C R g e k)
include l

theorem bound (ha : a ∈ V) (hb : b ∈ V) :
    ∃ T S, Bound V C R g e k T S ∧ a ∈ T ∧ b ∈ T := by
  obtain ⟨T,ht,tr,he⟩ := l.d.cover (l.d.pair ha hb)
  obtain ⟨S,hs,f⟩ := Total.fixed l.d ht l.c l.r
  exact ⟨T,S,⟨l,ht,tr,hs,f⟩,tr he (PSet.mem_pair.mpr (.inl (.refl _))),
    tr he (PSet.mem_pair.mpr (.inr (.refl _)))⟩

theorem directed {p q : P} (hp : k p ∈ g) (hq : k q ∈ g) :
    ∃ t, k t ∈ g ∧ t ≤ p ∧ t ≤ q := by
  obtain ⟨z,hz,hzp,hzq⟩ := l.gen.2.2.2.1 _ hp _ hq
  obtain ⟨t,et⟩ := (l.o.carrier _).mp (PSet.subset_iff.mp l.gen.1 hz)
  exact ⟨t,(PSet.Mem.congr_left et).mp hz,
    (l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr et (.refl _))).mp hzp),
    (l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr et (.refl _))).mp hzq)⟩

theorem hit_inf (u v : B) :
    selected e k g (u ⊓ v) ↔ selected e k g u ∧ selected e k g v := by
  constructor
  · rintro ⟨p,hp,le⟩
    exact ⟨⟨_,hp,le.trans inf_le_left⟩,⟨_,hp,le.trans inf_le_right⟩⟩
  · rintro ⟨⟨p,hp,u'⟩,⟨q,hq,v'⟩⟩
    obtain ⟨s,hs,x,y⟩ := l.directed hp hq
    exact ⟨_,hs,le_inf ((e.mono x).trans u') ((e.mono y).trans v')⟩

theorem decide_ground {D : Obj.{u}} (hd : D ∈ V) :
    (∃ p, k p ∈ g ∧ k p ∈ D) ∨ ∃ p, k p ∈ g ∧ ∀ q ≤ p, k q ∉ D := by
  have fm : Formula V (fun x => x ∈ D ∨ ∀ y ∈ C, pairSet y x ∈ R → ¬y ∈ D) := by
    have hc := l.c
    have hr := l.r
    ground_formula
  obtain ⟨A,ha,f⟩ := l.d.sep l.c _ fm
  have step (p : P) : ∃ q ≤ p, k q ∈ A := by
    by_cases h : ∃ q ≤ p, k q ∈ D
    · obtain ⟨q,hq,hq'⟩ := h
      exact ⟨_,hq,(f _).mpr ⟨l.o.inside _,.inl hq'⟩⟩
    refine ⟨p,le_rfl,(f _).mpr ⟨l.o.inside _,.inr ?_⟩⟩
    intro y hy hle hm
    obtain ⟨q,eq⟩ := (l.o.carrier _).mp hy
    exact h ⟨_,(l.o.order q p).mp ((PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp hle),
      (PSet.Mem.congr_left eq).mp hm⟩
  have dense : ∀ x ∈ C, ∃ y ∈ C, y ∈ A ∧ pairSet y x ∈ R := by
    intro x hx
    obtain ⟨p,ep⟩ := (l.o.carrier _).mp hx
    obtain ⟨q,hq,hq'⟩ := step p
    exact ⟨_,l.o.inside _,hq',(PSet.Mem.congr_left (pairSet_congr (.refl _) ep)).mpr
      ((l.o.order _ _).mpr hq)⟩
  obtain ⟨z,hz,hz'⟩ := l.gen.2.2.2.2 _ ha
    (PSet.subset_iff.mpr fun y hy => ((f _).mp hy).1) dense
  obtain ⟨p,ep⟩ := (l.o.carrier _).mp (PSet.subset_iff.mp l.gen.1 hz)
  have hp := (PSet.Mem.congr_left ep).mp hz
  rcases ((f _).mp ((PSet.Mem.congr_left ep).mp hz')).2 with he|he
  · exact .inl ⟨p,hp,he⟩
  · exact .inr ⟨p,hp,fun q hq => he _ (l.o.inside _) ((l.o.order _ _).mpr hq)⟩

theorem decide (f : Obj.{u} → Prop) (hf : Formula V f) :
    (∃ p, k p ∈ g ∧ f (k p)) ∨ ∃ p, k p ∈ g ∧ ∀ q ≤ p, ¬f (k q) := by
  obtain ⟨D,hd,df⟩ := l.d.sep l.c f hf
  rcases l.decide_ground hd with ⟨p,hp,h⟩|⟨p,hp,h⟩
  · exact .inl ⟨_,hp,((df _).mp h).2⟩
  · exact .inr ⟨_,hp,fun q hq hf' => h _ hq ((df _).mpr ⟨l.o.inside _,hf'⟩)⟩
end Context

def Possible (T C R S a b p : Obj.{u}) :=
  ∃ y ∈ T, ∃ w ∈ C, pairSet y w ∈ b ∧ pairSet p w ∈ R ∧ Rel S a y p

def Failure (T C R S a b p : Obj.{u}) :=
  ∃ x ∈ T, ∃ v ∈ C, pairSet x v ∈ a ∧ pairSet p v ∈ R ∧
    ∀ q ∈ C, pairSet q p ∈ R → ¬ Possible T C R S x b q

namespace Bound
variable (l : Bound V C R g e k T S)
include l

theorem possible (hm : Principal e m) (hn : Principal e n)
    (ha : pack e k m ∈ T) (hb : pack e k n ∈ T) (p : P) :
    Possible T C R S (pack e k m) (pack e k n) (k p) ↔
      ∃ j : n.idx, e.image p ≤ n.weight j ∧ e.image p ≤ beq m (n.item j) := by
  constructor
  · rintro ⟨y,_,w,_,he,hl,h⟩
    obtain ⟨j,t,ht,et⟩ := (pack_mem _ _ _ _).mp he
    obtain ⟨ey,ew⟩ := groundPair_inj et
    have hpt := (l.o.order p t).mp ((PSet.Mem.congr_left (pairSet_congr (.refl _) ew)).mp hl)
    exact ⟨j,(e.mono hpt).trans_eq ht,
      (fixed_beq l.o l.ref l.tr l.fixed hm (principal_at hn j).2 ha
        (child_mem l.tr hb hn j) p).mp (h.move (.refl _) ey (.refl _))⟩
  · rintro ⟨j,hle,h⟩
    obtain ⟨w,hw⟩ := (principal_at hn j).1
    have ht := child_mem l.tr hb hn j
    exact ⟨_,ht,_,l.o.inside w,(pack_mem _ _ _ _).mpr ⟨j,w,hw,.refl _⟩,
      (l.o.order _ _).mpr (l.ref _ _ (hle.trans_eq hw.symm)),
      (fixed_beq l.o l.ref l.tr l.fixed hm (principal_at hn j).2 ha ht p).mpr h⟩

theorem witness (hm : Principal e m) (hn : Principal e n)
    (ha : pack e k m ∈ T) (hb : pack e k n ∈ T) :
    selected e k g (mem m n) ↔ ∃ j : n.idx, selected e k g (n.weight j) ∧
      selected e k g (beq m (n.item j)) := by
  have hc := l.c
  have hr := l.r
  have ht := l.t
  have hs := l.s
  have h₁ := l.d.trans ht ha
  have h₂ := l.d.trans ht hb
  have fm : Formula V (Possible T C R S (pack e k m) (pack e k n)) := by
    unfold Possible Rel tag3
    ground_formula
  constructor
  · rintro ⟨p,hp,hp'⟩
    rcases l.toContext.decide _ fm with ⟨q,hq,h⟩|⟨q,hq,h⟩
    · obtain ⟨j,hj,hj'⟩ := (l.possible hm hn ha hb q).mp h
      exact ⟨j,⟨_,hq,hj⟩,⟨_,hq,hj'⟩⟩
    · obtain ⟨s,_,sp,sq⟩ := l.directed hp hq
      obtain ⟨j,t,ts,ht'⟩ := pick_sup (fun j => n.weight j ⊓ beq m (n.item j))
        ((e.mono sp).trans hp')
      exact (h t (ts.trans sq) ((l.possible hm hn ha hb t).mpr
        ⟨j,ht'.trans inf_le_left,ht'.trans inf_le_right⟩)).elim
  · rintro ⟨j,hj,hj'⟩
    obtain ⟨p,hp,hle⟩ := (l.hit_inf _ _).mpr ⟨hj,hj'⟩
    exact ⟨_,hp,le_iSup_of_le j hle⟩

end Bound
end IU1794.Extension.Internal.Ordinary.Total
end
