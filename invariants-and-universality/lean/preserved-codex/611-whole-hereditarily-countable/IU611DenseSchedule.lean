import IU611RowStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Refines (M : Sets.{u}) (d e : M.obj) :=
  ∀ p, M.mem p d → ∃ q, M.mem q e ∧ M.sub p q

omit z in
theorem refineSelf (d : M.obj) : Refines M d d := fun _ h => ⟨_,h,fun _ e => e⟩

omit z in
theorem Refines.trans (h : Refines M b d) (k : Refines M d e) : Refines M b e := by
  intro p hp
  obtain ⟨_,w,t⟩ := h _ hp
  obtain ⟨_,v,u⟩ := k _ w
  exact ⟨_,v,fun _ i => u _ (t _ i)⟩

omit z zn in
theorem refineUp (J : Inclusion N M) (h : Refines N D H) : Refines M (J.up D) (J.up H) := by
  intro x hx
  obtain ⟨_,e,rfl⟩ := (J.members _ _).mp hx
  obtain ⟨_,u,v⟩ := h _ e
  exact ⟨_,J.mem.mpr u,J.sub.mpr v⟩

theorem denseCommon (h : Dense M g d) (k : Dense M g e) :
    ∃ w, Dense M g w ∧ Refines M w d ∧ Refines M w e := by
  obtain ⟨w,l⟩ := separate e (P:=fun p => ∃ q, M.mem q d ∧ M.sub p q) (by repeat' foStep)
  refine ⟨_,⟨fun _ m => k.1 _ ((l _).mp m).1,?_⟩,fun _ m => ((l _).mp m).2,
    fun _ m => ⟨_,((l _).mp m).1,fun _ e => e⟩⟩
  intro p hp
  obtain ⟨_,u,t⟩ := h.2 _ hp
  obtain ⟨_,v,b⟩ := k.2 _ (h.1 _ u)
  exact ⟨_,(l _).mpr ⟨v,_,u,b⟩,fun _ i => t _ (b _ i)⟩

def Schedule (M : Sets.{u}) (h f : M.obj) :=
  M.Map f M.omega h ∧ ∀ d, M.mem d h → ∃ j, M.mem j M.omega ∧
    ∀ i, M.mem i M.omega → ¬ M.mem i j → Refines M (M.app f (M.succ i)) d

theorem eventuallyRefines (m : M.Map f M.omega h)
    (step : ∀ i, M.mem i M.omega → Refines M (M.app f (M.succ i)) (M.app f i))
    (hj : M.mem j M.omega) (v : Refines M (M.app f (M.succ j)) d) :
    ∀ i, M.mem i M.omega → ¬ M.mem i j → Refines M (M.app f (M.succ i)) d := by
  let P := fun i => ¬ M.mem i j → ∀ n a, n = M.succ i → M.atPair f n a → Refines M a d
  have q : ∀ i, M.mem i M.omega → P i := by
    refine induct (P:=P) ?_ ?_ ?_
    · apply L.D.unary;unfold P Refines;repeat' foStep
    · intro h n a l e
      rw [(val (graph m) e).2,l]
      rcases (omegaOrdinal M).2.2 _ _ z.infinity.1.1 hj with rfl|k|k
      · exact v
      · exact False.elim (h k)
      exact False.elim (z.empty_spec _ k)
    intro i hi ih no n a l e
    rw [(val (graph m) e).2,l]
    by_cases b : M.mem i j
    · obtain rfl := (leSucc b hj).resolve_left no
      exact v
    have k := z.infinity.1.2 _ hi
    exact (step _ k).trans (ih b _ _ rfl (m.2 _ k).2)
  exact fun _ hi no => q _ hi no _ _ rfl (m.2 _ (z.infinity.1.2 _ hi)).2

theorem scheduleExists (dc : DCR M) (hc : Cantor M c) (e : AllDense N G H)
    (sm : SmallUp J H) : ∃ f, Schedule M (J.up H) f := by
  have first := J.mem.mpr ((e G).mpr ⟨fun _ m => m,fun _ m => ⟨_,m,fun _ k => k⟩⟩)
  obtain ⟨u,k,i⟩ := sm
  let P := fun n b d => Refines M d b ∧
    ∀ v, M.mem v (J.up H) → M.atPair u v n → Refines M d v
  have step (n b) (_ : M.mem n M.omega) (hb : M.mem b (J.up H)) :
      ∃ d, M.mem d (J.up H) ∧ P n b d := by
    by_cases h : ∃ v, M.mem v (J.up H) ∧ M.atPair u v n
    · obtain ⟨_,v,y⟩ := h
      obtain ⟨_,hv,rfl⟩ := (J.members _ _).mp v
      obtain ⟨_,u',rfl⟩ := (J.members _ _).mp hb
      obtain ⟨_,hd,l,t⟩ := denseCommon ((e _).mp u') ((e _).mp hv)
      refine ⟨_,J.mem.mpr ((e _).mpr hd),refineUp J l,?_⟩
      intro z hz m
      obtain rfl := i _ _ v hz ((val (graph k) y).2.symm.trans (val (graph k) m).2)
      exact refineUp J t
    exact ⟨_,hb,refineSelf _,fun _ a c => False.elim (h ⟨_,a,c⟩)⟩
  obtain ⟨f,m,_,w⟩ := dcTimed dc hc (atMostTrans ⟨_,k,i⟩ (omegaSmall M))
    (R:=P) (by apply L.D.binary;unfold Timed P Refines;repeat' foStep) first step
  exact ⟨_,m,fun _ h => ⟨_,(k.2 _ h).1,eventuallyRefines m (fun _ a => (w _ a).1)
    (k.2 _ h).1 ((w _ (k.2 _ h).1).2 _ h (k.2 _ h).2)⟩⟩

end IU611.Fusion
