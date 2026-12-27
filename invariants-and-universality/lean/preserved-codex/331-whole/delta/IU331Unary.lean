import IU331Ranks
import CECanonical321
import IU311Whole

/-! The first refinement of §3.3.1. The order, arity graph, roster of
operations and both copies are internal sets of the original model. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : Γ → M.obj} {x y z s t Y f j e i I : M.obj}
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def domain (M : Model.{u}) := cut M (SetsH M) (X M)
theorem dom (s : M.obj) : M.mem s (domain M) ↔ X M s := by
  rw [domain,mem_cut _ (dX (V.root _)),mem_setsH]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

structure Host (M : Model.{u}) (Y f : M.obj) : Prop where
  graph : On M Y f
  inj : Injects M Y f
  hc : ∀ y, M.mem y Y → HC M (read M f y)
structure Copy (M : Model.{u}) (Y j : M.obj) : Prop where
  graph : On M (domain M) j
  inj : Injects M (domain M) j
  maps : ∀ s, X M s → M.mem (read M j s) Y

theorem fromCE (h : CE321.Listed M s) (k : CE321.Endless M s) : X M s := by
  obtain ⟨L,r,p⟩ := k
  obtain ⟨g,b,q⟩ := map_exists M.omega (f := read M L) (by fo)
  refine ⟨(CE321.Bridge.listed _).mpr h,g,b,?_,fun i hi => by rw [q i hi]; exact r ⟨i,hi⟩⟩
  intro x y hx hy v
  rw [q x hx,q y hy] at v
  exact congrArg N.v (p ⟨x,hx⟩ ⟨y,hy⟩ v)

theorem ceMaps (h : CE321.Copy M e) (p : Xh M s) : X M (read M e s) :=
  let r := h.maps _ ((CE321.Bridge.listed _).mp p)
  fromCE r.1 r.2

theorem ordWell (o : M.Ordinal I) : CE321.Well M I (CE321.elemOrder M I) := by
  refine ⟨⟨fun _ _ p => no_self M _ ((CE321.at_elem _ _ _).mp p).2.2,?_,?_⟩,?_⟩
  · intro a b c ha _ hc u v
    exact (CE321.at_elem _ _ _).mpr ⟨ha,hc,o.2.1 _ hc _
      ((CE321.at_elem _ _ _).mp v).2.2 _ ((CE321.at_elem _ _ _).mp u).2.2⟩
  · intro a b ha hb
    rcases o.2.2 a b ha hb with rfl|l|r
    · exact .inr (.inl rfl)
    · exact .inl ((CE321.at_elem _ _ _).mpr ⟨ha,hb,l⟩)
    · exact .inr (.inr ((CE321.at_elem _ _ _).mpr ⟨hb,ha,r⟩))
  · intro d _ a ha
    obtain ⟨b,hb,k⟩ := M.foundation d (fun u => M.empty_spec _ (u ▸ ha))
    exact ⟨b,hb,fun c hc v => k c ((CE321.at_elem _ _ _).mp v).2.2 hc⟩

def joint1 (M : Model.{u}) (s t : M.obj) :=
  CE321.joint M (1 : N M).v (1 : N M).v (unary M s) (unary M t)

theorem unary_col (s r : M.obj) :
    CE321.col M (1 : N M).v (unary M s) r =
      if M.mem r s then (1 : N M).v else M.empty := by
  apply M.ext
  intro x
  rw [CE321.mem_col]
  by_cases h : M.mem r s
  · rw [ite_eq_left h]
    exact ⟨And.left,fun hx => ⟨hx,by rwa [(unary_spec s).2 _ hx]⟩⟩
  · rw [ite_eq_right h]
    exact iff_of_false (fun ⟨hx,u⟩ => h (by rwa [← (unary_spec s).2 _ hx])) (M.empty_spec _)

theorem joint_sub (hx : Xh M x) (hy : Xh M y)
    (l : M.sub x y → M.sub s t) (r : M.sub y x → M.sub t s) :
    M.sub (joint1 M s t) (joint1 M x y) := by
  have j' := CE321.in_joint (M:=M) (1 : N M).v (1 : N M).v (unary M x) (unary M y)
  have edge {a b : M.obj} (h : ¬ M.sub a b) :
      ∃ w, M.mem w a ∧ ¬ M.mem w b :=
    byContradiction fun k => h fun w hw => byContradiction fun n => k ⟨w,hw,n⟩
  have meet : CE321.Meets M (1 : N M).v (1 : N M).v (unary M s) (unary M t) (joint1 M x y) := by
    refine ⟨j'.1,j'.2.1,j'.2.2.1,?_⟩
    intro w _
    rw [unary_col,unary_col]
    by_cases p : M.mem w s <;> by_cases q : M.mem w t
    · rw [ite_eq_left p,ite_eq_left q]; exact j'.2.1
    · rw [ite_eq_left p,ite_eq_right q]
      obtain ⟨u,hu,nu⟩ := edge (a:=x) (b:=y) (fun k => q (l k w p))
      have a := j'.2.2.2 u ((M.power_spec _ _).mp ((show Xh M x from by assumption).sub _ hu))
      rwa [unary_col,unary_col,ite_eq_left hu,ite_eq_right nu] at a
    · rw [ite_eq_right p,ite_eq_left q]
      obtain ⟨u,hu,nu⟩ := edge (a:=y) (b:=x) (fun k => p (r k w q))
      have a := j'.2.2.2 u ((M.power_spec _ _).mp ((show Xh M y from by assumption).sub _ hu))
      rwa [unary_col,unary_col,ite_eq_right nu,ite_eq_left hu] at a
    · rw [ite_eq_right p,ite_eq_right q]; exact j'.1
  exact fun a ha => ((CE321.mem_joint _ _ _ _ _).mp ha).2 _ meet

theorem joint_eq (hs : Xh M s) (ht : Xh M t) (hx : Xh M x) (hy : Xh M y)
    (l : M.sub s t ↔ M.sub x y) (r : M.sub t s ↔ M.sub y x) :
    joint1 M s t = joint1 M x y :=
  CE321.subeq (joint_sub hx hy l.mpr r.mpr) (joint_sub hs ht l.mp r.mp)

theorem xpair (i k : N M) :
    Xh M (M.pair (CE321.singletonReal i) (CE321.singletonReal k)) := by
  let a := CE321.singletonReal i
  let b := CE321.singletonReal k
  have ha := CE321.single_real i
  have hb := CE321.single_real k
  obtain ⟨p,_,r⟩ := map_exists M.omega (f := fun j => if j = M.empty then a else b)
    (by apply V.ite <;> fo)
  apply (CE321.Bridge.listed _).mpr
  refine ⟨fun z hz => (M.power_spec _ _).mpr ?_,p,fun z => ?_⟩
  · rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact ha
    · exact hb
  · rw [M.pair_spec]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨ha,0,(r _ (0 : N M).ok).trans (ite_eq_left rfl)⟩
      · exact ⟨hb,1,(r _ (1 : N M).ok).trans (ite_eq_right (CE321.one_ne M))⟩
    · rintro ⟨_,m,rfl⟩
      rw [r _ m.ok]; split
      · exact .inl rfl
      · exact .inr rfl

def Const (M : Model.{u}) (u : M.obj → M.obj) :=
  ∀ s t, Xh M s → Xh M t → u s = u t
def Inj (M : Model.{u}) (u : M.obj → M.obj) :=
  ∀ s t, Xh M s → Xh M t → u s = u t → s = t

theorem fork (M : Model.{u}) :
    ∃ a b c, Xh M a ∧ Xh M b ∧ Xh M c ∧ M.sub a c ∧ ¬ M.sub c a ∧
      ¬ M.sub a b ∧ ¬ M.sub b a ∧ ¬ M.sub c b ∧ ¬ M.sub b c := by
  let r := @CE321.singletonReal M
  have u : r 1 ≠ r 0 := fun e => sn 0 (CE321.single_inj e)
  have v : r (S 1) ≠ r 0 := fun e => sn 1 (CE321.single_inj e)
  have w : r (S 1) ≠ r 1 := fun e => ne_of_lt (next 1) (CE321.single_inj e.symm)
  have p (a b) : M.mem a (M.pair a b) := (M.pair_spec _ _ _).mpr (.inl rfl)
  have q (a b) : M.mem b (M.pair a b) := (M.pair_spec _ _ _).mpr (.inr rfl)
  have m (a b) (h : M.mem a (M.pair b b)) := ((M.pair_spec _ _ _).mp h).elim id id
  refine ⟨_,_,_,xpair 0 0,xpair 1 1,xpair 0 (S 1),?_,?_,?_,?_,?_,?_⟩
  · intro z hz; exact (M.pair_spec _ _ _).mpr (.inl (m _ _ hz))
  · exact fun h => v (m _ _ (h _ (q _ _)))
  · exact fun h => u (m _ _ (h _ (p _ _))).symm
  · exact fun h => u (m _ _ (h _ (p _ _)))
  · exact fun h => w (m _ _ (h _ (q _ _)))
  · exact fun h => ((M.pair_spec _ _ _).mp (h _ (p _ _))).elim u (fun e => w e.symm)

theorem dichotomy {u : M.obj → M.obj}
    (h : ∀ a b c d, Xh M a → Xh M b → Xh M c → Xh M d →
      joint1 M a b = joint1 M c d → u a = u b → u c = u d) :
    Const M u ∨ Inj M u := by
  have up (a b) (p : Xh M a) (q : Xh M b) (ab : M.sub a b) (ba : ¬ M.sub b a)
      (eq : u a = u b) : Const M u := by
    have k (s) (hs : Xh M s) : u M.empty = u s := by
      by_cases z : M.sub s M.empty
      · rw [CE321.subeq z (CE321.emsub _)]
      exact h _ _ _ _ p q (empty_Xh M) hs
        (joint_eq p q (empty_Xh M) hs (iff_of_true ab (CE321.emsub _)) (iff_of_false ba z)) eq
    exact fun s t l r => (k s l).symm.trans (k t r)
  by_cases c : Const M u
  · exact .inl c
  right
  intro s t hs ht e
  by_cases a : M.sub s t
  · exact CE321.subeq a (byContradiction fun b => c (up s t hs ht a b e))
  by_cases b : M.sub t s
  · exact (c (up t s ht hs b a e.symm)).elim
  obtain ⟨x,y,z,hx,hy,hz,xz,zx,xy,yx,zy,yz⟩ := fork M
  have l := h _ _ _ _ hs ht hx hy (joint_eq hs ht hx hy (iff_of_false a xy) (iff_of_false b yx)) e
  have r := h _ _ _ _ hs ht hz hy (joint_eq hs ht hz hy (iff_of_false a zy) (iff_of_false b yz)) e
  exact (c (up x z hx hz xz zx (l.trans r.symm))).elim

def see (M : Model.{u}) (f j e i s : M.obj) :=
  layer M (read M f (read M j (read M e s))) i

def operation (M : Model.{u}) (f j i : M.obj) :=
  tab M (Inputs M (1 : N M).v) fun t => layer M (read M f (read M j (read M t M.empty))) i
theorem vOp (f j : M.obj) (h : V A a) :
    V A (fun x => operation M f j (a x)) := by
  unfold operation
  repeat' first | with_reducible apply vTab | with_reducible apply vLayer | step311

theorem op_read (f j i : M.obj) (ce : CE321.Copy M e) (hs : Xh M s) :
    CE321.ans M e (operation M f j i) (1 : N M).v (unary M s) = see M f j e i s := by
  unfold CE321.ans operation see
  rw [← CE321.Bridge.act_eq,one_act,(tab_spec _ (by
    repeat' first | with_reducible apply vLayer | step311)).2 _
      ((mem_inputs _ _).mpr (one_input (ceMaps ce hs))),
    (unary_spec _).2 M.empty (next (0 : N M))]

theorem roster (ad : AD M) (o : M.Ordinal I) (f j : M.obj) :
    ∃ F e, On M I F ∧ (∀ i, M.mem i I → read M F i = operation M f j i) ∧
      CE321.Copy M e ∧ ∀ i, M.mem i I → Const M (see M f j e i) ∨ Inj M (see M f j e i) := by
  obtain ⟨u,_,hu⟩ := map_exists I (V.const (1 : N M).v)
  obtain ⟨F,g,hF⟩ := map_exists I (vOp f j (V.root M))
  obtain ⟨e,ce,_,_,_,ans⟩ := CE321.eqcanon_internal M ad _ _ (ordWell o) u F
  refine ⟨F,e,g,hF,ce,fun i hi => dichotomy ?_⟩
  have law := (ans i hi).2
  unfold CE321.ar at law
  rw [hu i hi,asN_v,hF i hi] at law
  intro a b c d ha hb hc hd eq hab
  have test (s t) (p : Xh M s) (q : Xh M t) :=
    law _ _ ((CE321.Bridge.vector _ _).mp (one_vector p))
      ((CE321.Bridge.vector _ _).mp (one_vector q))
  have l := test a b ha hb
  have r := test c d hc hd
  unfold CE321.agrees at l r
  unfold joint1 at eq
  rw [op_read _ _ _ ce ha,op_read _ _ _ ce hb,eq] at l
  rw [op_read _ _ _ ce hc,op_read _ _ _ ce hd] at r
  exact r.mpr (l.mp hab)

def First (M : Model.{u}) (f j e i : M.obj) :=
  M.Ordinal i ∧ Inj M (see M f j e i) ∧ ∀ k, M.mem k i → Const M (see M f j e k)

theorem first (ad : AD M) (H : Host M Y f) (J : Copy M Y j) :
    ∃ e i, CE321.Copy M e ∧ First M f j e i := by
  obtain ⟨s,hs⟩ := IU823FO.replace Y (f := fun y => rk M (read M f y))
    (vRk ((V.const _).rd (V.root M)))
  obtain ⟨I,o,b⟩ := bound_ordinals (S:=s) (M:=M) (by
    intro x hx; obtain ⟨y,hy,rfl⟩ := (hs x).mp hx; exact (H.hc y hy).good.ord)
  obtain ⟨_,e,_,_,ce,dich⟩ := roster ad o f j
  have yes : ∃ i, M.mem i I ∧ ¬ Const M (see M f j e i) := by
    apply byContradiction
    intro no
    obtain ⟨a,c,_,ha,hc,_,_,_,ac,_⟩ := fork M
    have p := ceMaps ce ha
    have q := ceMaps ce hc
    have k (y) (hy : M.mem y Y) : Const M (see M f j e (rk M (read M f y))) :=
      byContradiction fun n => no ⟨_,b _ ((hs _).mpr ⟨y,hy,rfl⟩),n⟩
    have u := J.maps _ p
    have v := J.maps _ q
    have r := recover (H.hc _ u) (H.hc _ v) (k _ u a c ha hc) (k _ v a c ha hc)
    have eq := ce.injective a c ((CE321.Bridge.listed _).mp ha) ((CE321.Bridge.listed _).mp hc)
      (J.inj _ _ ((dom _).mpr p) ((dom _).mpr q) (H.inj _ _ u v r))
    exact ac (eq ▸ CE321.subrefl _)
  obtain ⟨i,hi,no⟩ := yes
  obtain ⟨k,hk,nk,m⟩ := least (p := fun v => ¬ Const M (see M f j e v))
    (by unfold Const see; repeat' first | with_reducible apply vLayer | step311) hi no
  exact ⟨e,k,ce,mem_is_ordinal o hk,(dich k hk).resolve_left nk,
    fun v hv => byContradiction (m v hv (o.1 _ hk _ hv))⟩

end IU331
