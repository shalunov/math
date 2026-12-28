import ProjectedRange1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

open IU1634.Syntax.LMSW (tri)

theorem taller (h : V.mem i V.omegaTwo) (g : V.mem j V.omegaTwo) :
    ∃ b, V.mem b V.omegaTwo ∧ V.mem i b ∧ V.mem j b := by
  have k := (inf_two V).1.1
  rcases k.2.2 _ _ h g with rfl|u|u
  · obtain ⟨b,t,r⟩ := larger (inf_two V) h
    exact ⟨b,t,r,r⟩
  · obtain ⟨b,t,r⟩ := larger (inf_two V) g
    exact ⟨b,t,k.2.1 _ t _ r _ u,r⟩
  obtain ⟨b,t,r⟩ := larger (inf_two V) h
  exact ⟨b,t,r,k.2.1 _ t _ r _ u⟩

variable (l₀ : Layer P Q)
theorem advance (v : Scale V) (c : Coded V P) (d : Coded V Q)
    (cl : ClosedAt Q V.omegaOne) (ha : V.mem A V.omegaTwo)
    (hq : Q.valid q) (u : Misses P (doubleMark P o a V.omegaTwo V.omegaTwo) p) :
    ∃ w b, Refines Q w q ∧ V.mem b V.omegaTwo ∧ V.mem A b ∧ RangeBelow l₀ o a p w A b := by
  obtain ⟨S,g,r,m⟩ := at_projection l₀ c d o a p q A
  have s := fun i e => (g i e).1
  have count := l₀.item_bound v (next_low V.laws.omegaTwo_spec ha) s r
  obtain ⟨C,e,j⟩ := image_sub (resDF V) S V.omegaTwo (fun _ h => (s _ h).2.2.2.1)
  have sub : V.sub C V.omegaTwo := by
    intro y hy
    obtain ⟨t,k,rfl⟩ := (e _).mp hy
    exact (s _ k).2.2.2.1
  obtain ⟨z,hz,bz⟩ := regular (inf_one V) V.laws.omegaTwo_spec sub (IU16410.ZFCModel.trans j count)
  obtain ⟨b,hb,ab,zb⟩ := taller ha hz
  obtain ⟨D,_,t,_⟩ := d
  obtain ⟨Y,h,y⟩ := image_sub (F:=fun i => l₀.top (π₀ V i))
    (fun i => l₀.formula (fieldDF V false i)) S D
    (fun _ h => (t _).mpr (l₀.valid _ (s _ h).1.1))
  have down (i) (hi : V.mem i Y) : Refines Q i q := by
    obtain ⟨_,w,rfl⟩ := (h _).mp hi
    exact (g _ w).2
  have chain : Descending Q Y := by
    intro x z hx hy
    obtain ⟨i,hi,rfl⟩ := (h _).mp hx
    obtain ⟨k,hk,rfl⟩ := (h _).mp hy
    by_cases eq : i = k
    · subst k
      exact .inl (self (l₀.valid _ (s _ hi).1.1))
    exact (r _ _ hi hk eq).1
  obtain ⟨w,l,low⟩ := cl _ hq _ (IU16410.ZFCModel.trans y count) down chain
  refine ⟨w,b,l,hb,ab,?_⟩
  intro t x y tp tw hx hy read
  apply (inf_two V).1.1.2.1 _ hb _ zb
  apply bz
  obtain ⟨k,kt,clean⟩ := l₀.dense _ tp.1
  have kp := kt.trans tp
  have kw := (l₀.mono _ _ kt).trans tw
  have read' := InName.mono read kt
  have ins := m _ _ _ kp (kw.trans l) clean hx hy read'
  by_contra no
  apply no
  refine (e _).mpr ⟨_,ins ?_,by simp only [res,tri,π₁_pair]⟩
  intro i hi
  simp only [Layer.apart,tri,arg,π₀_pair,π₁_pair]
  refine ⟨.inl (kw.trans (low _ ((h _).mpr ⟨_,hi,rfl⟩))),?_⟩
  rintro rfl ⟨w,wk,wi⟩
  have record := s _ hi
  apply u _ (wi.trans record.1)
  exact ⟨_,_,_,(inf_two V).1.1.1 _ ha _ hx,hy,record.2.2.2.1,
    fun g => no ((e _).mpr ⟨_,hi,g.symm⟩),InName.mono read' wk,InName.mono record.2.2.2.2 wi⟩

end IU1636.Relative
