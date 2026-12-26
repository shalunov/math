import Receiver621
import IU611Obstruction

open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {a b c q r f x y i j : M.obj}

/-- All operations, including application and the internal naturals, are shared. -/
theorem from611 (M : Sets.{u}) [h : IU611.ZF M] : ZF M :=
  ⟨h.ext,h.empty_spec,h.pair_spec,h.union_spec,h.power_spec,h.infinity,h.foundation,
    h.separation,h.replacement,h.application⟩

theorem ZF.binary (h : ZF M) : M.mem i M.two ↔ i = M.empty ∨ i = M.one := by
  rw [Sets.two,h.succMem]
  exact or_congr (h.succMem.trans ⟨fun e => e.resolve_left (h.empty _),Or.inr⟩) Iff.rfl

def Support (M : Sets.{u}) (x a : M.obj) : Prop :=
  ∀ i, M.mem i a ↔ M.mem i M.omega ∧ M.atPair x i M.one

theorem ZF.supportDef (h : ZF M) : D2 M (Support M) := by
  intro C x a hx ha
  unfold Support
  apply Ctx.all
  exact Ctx.iff (Ctx.mem C.head (Ctx.lift ha)) (Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
    (Ctx.edge h (Ctx.lift hx) C.head (Ctx.const _ _)))

theorem ZF.bits (h : ZF M) (ha : M.mem a (Cantor M)) :
    ∃ x, M.Map x M.omega M.two ∧ Support M x a := by
  let R := fun i v => (M.mem i a ∧ v = M.one) ∨ (¬ M.mem i a ∧ v = M.empty)
  have dr : D2 M R := by
    intro C i v hi hv
    exact Ctx.disj (Ctx.conj (Ctx.mem hi (C.const _)) (Ctx.eq hv (C.const _)))
      (Ctx.conj (Ctx.neg (Ctx.mem hi (C.const _))) (Ctx.eq hv (C.const _)))
  obtain ⟨x,mx,ev⟩ := h.graph M.omega M.two dr (by
    intro i _
    by_cases e : M.mem i a
    · exact ⟨_,h.binary.mpr (.inr rfl),.inl ⟨e,rfl⟩,
        fun _ _ v => (v.resolve_right (fun t => t.1 e)).2⟩
    · exact ⟨_,h.binary.mpr (.inl rfl),.inr ⟨e,rfl⟩,
        fun _ _ v => (v.resolve_left (fun t => e t.1)).2⟩)
  refine ⟨x,mx,?_⟩
  intro i
  constructor
  · intro e
    have hi := (h.power _ _).mp ha _ e
    exact ⟨hi,(h.edge_iff mx _ _).mpr ⟨hi,((ev i hi).resolve_right (fun t => t.1 e)).2⟩⟩
  · rintro ⟨hi,t⟩
    exact ((ev i hi).resolve_right (fun e => h.succNe M.empty
      ((h.map_eval mx t).2.symm.trans e.2))).1

theorem Support.bit (s : Support M x a) (h : ZF M) (mx : M.Map x M.omega M.two)
    (hi : M.mem i M.omega) : M.mem i a ↔ M.app x i = M.one :=
  (s _).trans ⟨fun e => (h.map_eval mx e.2).2,fun e => ⟨hi,(h.edge_iff mx _ _).mpr ⟨hi,e⟩⟩⟩

theorem Support.agree (s : Support M x a) (t : Support M y b) (h : ZF M)
    (mx : M.Map x M.omega M.two) (my : M.Map y M.omega M.two) (hi : M.mem i M.omega) :
    M.app x i = M.app y i ↔ (M.mem i a ↔ M.mem i b) := by
  rw [s.bit h mx hi,t.bit h my hi]
  constructor
  · intro e
    rw [e]
  · intro e
    rcases h.binary.mp (mx.2 _ hi).1 with x0|x1
    · rcases h.binary.mp (my.2 _ hi).1 with y0|y1
      · exact x0.trans y0.symm
      · exact (e.mpr y1).trans y1.symm
    · exact x1.trans (e.mp x1).symm

theorem ZF.graphExt (h : ZF M) {g : M.obj} (mf : M.Map f a c) (mg : M.Map g a c)
    (ev : ∀ i, M.mem i a → M.app f i = M.app g i) : f = g := by
  apply h.ext
  intro t
  constructor
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mf.1 _ ht
    rw [ev i hi]
    exact (mg.2 _ hi).2
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mg.1 _ ht
    rw [← ev i hi]
    exact (mf.2 _ hi).2

theorem ZF.binaryBridge (h : ZF M) (C : IU611.Cantor M c) :
    ∃ g, M.Map g c (Cantor M) ∧ M.InjOn g c ∧ M.Onto g c (Cantor M) ∧
      (∀ x, M.mem x c → Support M x (M.app g x)) ∧
      ∀ x y, M.mem x c → M.mem y c →
        (IU611.E0 M x y ↔ EZero M (M.app g x) (M.app g y)) := by
  obtain ⟨g,mg,ev⟩ := h.graph c (Cantor M) h.supportDef (by
    intro x _
    obtain ⟨a,ha⟩ := h.sep M.omega (P := fun i => M.atPair x i M.one)
      (fun C _ hi => Ctx.edge h (C.const _) hi (C.const _))
    exact ⟨a,(h.power _ _).mpr (fun _ e => ((ha _).mp e).1),ha,
      fun _ _ e => h.ext _ _ (fun i => (e i).trans (ha i).symm)⟩)
  refine ⟨g,mg,?_,?_,ev,?_⟩
  · intro x y hx hy e
    apply h.graphExt ((C _).mp hx) ((C _).mp hy)
    intro i hi
    exact ((ev x hx).agree (ev y hy) h ((C _).mp hx) ((C _).mp hy) hi).mpr (by rw [e])
  · intro a ha
    obtain ⟨x,mx,ex⟩ := h.bits ha
    have hx := (C x).mpr mx
    exact ⟨x,hx,h.ext _ _ (fun i => (ev x hx i).trans (ex i).symm)⟩
  · intro x y hx hy
    have eq := fun i (hi : M.mem i M.omega) =>
      (ev x hx).agree (ev y hy) h ((C _).mp hx) ((C _).mp hy) hi
    exact ⟨fun ⟨n,hn,t⟩ => ⟨n,hn,fun i hi k => (eq i hi).mp (t i hi k)⟩,
      fun ⟨n,hn,t⟩ => ⟨n,hn,fun i hi k => (eq i hi).mpr (t i hi k)⟩⟩

theorem EZero.refl (h : ZF M) (x : M.obj) : EZero M x x :=
  ⟨_,h.zero,fun _ _ _ => Iff.rfl⟩

theorem EZero.symm (e : EZero M x y) : EZero M y x := by
  obtain ⟨n,hn,t⟩ := e
  exact ⟨n,hn,fun _ hi k => (t _ hi k).symm⟩

theorem EZero.trans (e : EZero M x y) (h : ZF M) (d : EZero M y a) : EZero M x a := by
  obtain ⟨n,hn,t⟩ := e
  obtain ⟨m,hm,s⟩ := d
  obtain ⟨k,hk,nk,mk⟩ := h.upper hn hm
  exact ⟨k,hk,fun _ hi v => (t _ hi (fun r => v (nk _ r))).trans
      (s _ hi (fun r => v (mk _ r)))⟩

theorem EClass.same (u : EClass M x a) (v : EClass M y b) (h : ZF M)
    (hy : M.mem y (Cantor M)) : a = b ↔ EZero M x y := by
  constructor
  · rintro rfl
    exact ((u _).mp ((v y).mpr ⟨hy,EZero.refl h y⟩)).2
  · intro e
    apply h.ext
    intro i
    rw [u,v]
    exact and_congr_right fun _ => ⟨e.symm.trans h,e.trans h⟩

theorem ZF.projZero (h : ZF M) (Q : QuotientZero M q) :
    ∃ p, M.Map p (Cantor M) q ∧ M.Onto p (Cantor M) q ∧
      (∀ x, M.mem x (Cantor M) → EClass M x (M.app p x)) ∧
      ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
        (M.app p x = M.app p y ↔ EZero M x y) := by
  obtain ⟨p,mp,ev⟩ := h.graph (Cantor M) q h.eClassDef (by
    intro x hx
    obtain ⟨a,ea⟩ := h.hasEclass x
    exact ⟨a,(Q _).mpr ⟨x,hx,ea⟩,ea,fun b _ e => (e.same ea h hx).mpr (EZero.refl h x)⟩)
  refine ⟨p,mp,?_,ev,fun _ _ hx hy => (ev _ hx).same (ev _ hy) h hy⟩
  intro a ha
  obtain ⟨x,hx,e⟩ := (Q _).mp ha
  exact ⟨x,hx,((ev _ hx).same e h hx).mpr (EZero.refl h x)⟩

section
variable [z : IU611.ZF M]

theorem quotientBridge (C : IU611.Cantor M c) (R : IU611.Quotient M c r)
    (Q : QuotientZero M q) : M.AtMost r q := by
  have h := from611 M
  obtain ⟨g,mg,_,_,_,ker⟩ := h.binaryBridge C
  obtain ⟨p,mp,_,_,eq⟩ := h.projZero Q
  obtain ⟨u,mu,e⟩ := h.comp mg mp
  apply (IU611.injectionIff C R).mpr
  refine ⟨u,mu,?_⟩
  intro x y hx hy
  rw [e x hx,e y hy,eq _ _ (mg.2 _ hx).1 (mg.2 _ hy).1]
  exact (ker _ _ hx hy).symm

theorem noPower (ad : IU611.AD M) (Q : QuotientZero M q) (o : M.Ordinal a) :
    ¬ M.AtMost q (M.power a) := by
  obtain ⟨c,r,_,hc,hr,_⟩ := IU611.setsExist M
  exact fun e => IU611.noInjectionPower ad hc hr o
    ((from611 M).trans (quotientBridge hc hr Q) e)

end
end IU621
