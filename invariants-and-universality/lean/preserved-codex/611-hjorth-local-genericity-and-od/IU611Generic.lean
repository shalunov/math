import IU611Dependent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


def Dense (M : Sets.{u}) (P d : M.obj) :=
  M.sub d P ∧ ∀ p, M.mem p P → ∃ q, M.mem q d ∧ M.sub q p

def Avoids (M : Sets.{u}) (P a : M.obj) :=
  ∀ p x, M.mem p P → M.mem x a → ∃ q, M.mem q P ∧ M.sub q p ∧ ¬ M.mem x q

def Requirement (M : Sets.{u}) (a b f g i p q : M.obj) :=
  M.sub q p ∧ (∀ x, M.mem x a → M.atPair f x i → ¬ M.mem x q) ∧
    ∀ d, M.mem d b → M.atPair g d i → M.mem q d

theorem meetRequirement (mf : M.Map f a M.omega) (jf : M.InjOn f a)
    (mg : M.Map g b M.omega) (jg : M.InjOn g b) (avoid : Avoids M s a)
    (dense : ∀ d, M.mem d b → Dense M s d) (i : M.obj) (hp : M.mem p s) :
    ∃ q, M.mem q s ∧ Requirement M a b f g i p q := by
  have first : ∃ y, M.mem y s ∧ M.sub y p ∧ ∀ x, M.mem x a → M.atPair f x i → ¬ M.mem x y := by
    by_cases h : ∃ x, M.mem x a ∧ M.atPair f x i
    · obtain ⟨x,hx,e⟩ := h
      obtain ⟨y,hy,l,k⟩ := avoid _ _ hp hx
      refine ⟨_,hy,l,?_⟩
      intro w hw m
      obtain rfl := jf _ _ hx hw ((val (graph mf) e).2.symm.trans (val (graph mf) m).2)
      exact k
    exact ⟨_,hp,fun _ e => e,fun _ u v => False.elim (h ⟨_,u,v⟩)⟩
  obtain ⟨y,hy,sub,skip⟩ := first
  by_cases h : ∃ d, M.mem d b ∧ M.atPair g d i
  · obtain ⟨d,hd,e⟩ := h
    obtain ⟨q,hq,l⟩ := (dense _ hd).2 _ hy
    refine ⟨_,(dense _ hd).1 _ hq,fun _ w => sub _ (l _ w),
      fun _ u v m => skip _ u v (l _ m),?_⟩
    intro w hw m
    obtain rfl := jg _ _ hd hw ((val (graph mg) e).2.symm.trans (val (graph mg) m).2)
    exact hq
  exact ⟨_,hy,sub,skip,fun _ u v => False.elim (h ⟨_,u,v⟩)⟩

def GenericChain (M : Sets.{u}) (s b p f : M.obj) :=
  M.Map f M.omega s ∧ M.app f M.empty = p ∧
    (∀ i, M.mem i M.omega → M.sub (M.app f (M.succ i)) (M.app f i)) ∧
    ∀ d, M.mem d b → ∃ i, M.mem i M.omega ∧ M.mem (M.app f i) d

theorem genericAvoiding (dc : DCR M) (hc : Cantor M c) (sm : Small M s)
    (ca : M.AtMost a M.omega) (cb : M.AtMost b M.omega) (avoid : Avoids M s a)
    (dense : ∀ d, M.mem d b → Dense M s d) (hp : M.mem p s) :
    ∃ f, GenericChain M s b p f ∧
      ∀ x, M.mem x a → ∃ i, M.mem i M.omega ∧ ¬ M.mem x (M.app f i) := by
  obtain ⟨f,m,j⟩ := ca
  obtain ⟨g,l,k⟩ := cb
  have dr : DefRel M (Timed M (Requirement M a b f g)) := by
    apply D.binary;unfold Timed Requirement;repeat' foStep
  obtain ⟨h,mh,init,spec⟩ := dcTimed dc hc sm dr hp
    (fun i _ _ => meetRequirement m j l k avoid dense i)
  refine ⟨h,⟨mh,init,fun i hi => (spec i hi).1,?_⟩,?_⟩
  · intro d hd
    have e := l.2 _ hd
    exact ⟨_,z.infinity.1.2 _ e.1,(spec _ e.1).2.2 _ hd e.2⟩
  intro x hx
  have e := m.2 _ hx
  exact ⟨_,z.infinity.1.2 _ e.1,(spec _ e.1).2.1 _ hx e.2⟩

theorem genericChain (dc : DCR M) (hc : Cantor M c) (sm : Small M s)
    (cb : M.AtMost b M.omega) (dense : ∀ d, M.mem d b → Dense M s d) (hp : M.mem p s) :
    ∃ f, GenericChain M s b p f := by
  obtain ⟨f,w,_⟩ := genericAvoiding dc hc sm
    (subsetInj (fun _ h => False.elim (z.empty_spec _ h))) cb
    (fun _ _ _ hx => False.elim (z.empty_spec _ hx)) dense hp
  exact ⟨_,w⟩

theorem chainBelow (h : GenericChain M s b p f)
    (hj : M.mem j M.omega) (hij : M.mem i j ∨ i = j) : M.sub (M.app f j) (M.app f i) := by
  have step : ∀ n, M.mem n M.omega →
      ∀ y, M.atPair f n y → M.mem i n ∨ i = n → M.sub y (M.app f i) := by
    apply induct (P:=fun n => ∀ y, M.atPair f n y → M.mem i n ∨ i = n → M.sub y (M.app f i))
    · apply D.unary;repeat' foStep
    · intro y k e
      rw [(val (graph h.1) k).2]
      rcases e with l|rfl
      · exact False.elim (z.empty_spec _ l)
      exact fun _ w => w
    intro n hn ih y k e
    rw [(val (graph h.1) k).2]
    rcases e with l|rfl
    · exact fun _ w => ih _ (h.1.2 _ hn).2 (succMem.mp l) _ (h.2.2.1 _ hn _ w)
    exact fun _ w => w
  exact step _ hj _ (h.1.2 _ hj).2 hij

end IU611.Hjorth
