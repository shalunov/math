import IU622Restriction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

theorem successor_eq (Z : ZF M) {a b : M.obj} (h : M.succ a = M.succ b) : a = b := by
  have e := (mem_succ Z a a).mpr (.inr rfl)
  have f := (mem_succ Z b b).mpr (.inr rfl)
  rw [h] at e
  rw [← h] at f
  rcases (mem_succ Z _ _).mp e with ab|ab
  · rcases (mem_succ Z _ _).mp f with ba|ba
    · have p : M.mem a (M.pair a b) := (Z.pair _ _ _).mpr (.inl rfl)
      have q : M.mem b (M.pair a b) := (Z.pair _ _ _).mpr (.inr rfl)
      obtain ⟨c,hc,w⟩ := Z.foundation (M.pair a b) (fun h' => Z.empty _ (h' ▸ p))
      rcases (Z.pair _ _ _).mp hc with rfl|rfl
      · exact (w _ ba q).elim
      · exact (w _ ab p).elim
    · exact ba.symm
  · exact ab

theorem V.successor {e : Env M A} {x y : A → M.obj} (Z : ZF M) (hx : V e x) (hy : V e y) :
    D e (fun i => y i = M.succ (x i)) := by
  have d : D e (fun i => ∀ z, M.mem z (y i) ↔ M.mem z (x i) ∨ z = x i) := by
    apply D.all
    exact ((last e).mem hy.up).iff (((last e).mem hx.up).or ((last e).eq hx.up))
  exact d.congr fun _ => ⟨fun k => Z.ext _ _ fun z => (k z).trans (mem_succ Z _ _).symm,
    fun h z => by rw [h]; exact mem_succ Z _ _⟩

theorem cases_nat (Z : ZF M) : ∀ i, M.mem i M.omega →
    i = M.empty ∨ ∃ j, M.mem j M.omega ∧ i = M.succ j := by
  let s := push M.empty (fun _ => M.omega)
  let e : Env M M.obj := ⟨fun x => push x s⟩
  have I : V e id := ⟨0,fun _ => rfl⟩
  have O : V e (fun _ => M.empty) := ⟨1,fun _ => rfl⟩
  have W : V e (fun _ => M.omega) := ⟨2,fun _ => rfl⟩
  apply nat_ind Z s
  · apply D.or (I.eq O)
    apply D.ex
    exact ((last e).mem W.up).and (V.successor Z (last e) I.up)
  · exact .inl rfl
  · exact fun j hj _ => .inr ⟨j,hj,rfl⟩

theorem zero_ne_succ (Z : ZF M) (j : M.obj) : M.empty ≠ M.succ j := by
  intro h
  have s := (mem_succ Z j j).mpr (.inr rfl)
  rw [← h] at s
  exact Z.empty _ s

/-- Build the graph of a definable internal operation. -/
theorem graph_of (Z : ZF M) (a b : M.obj) (s : Nat → M.obj) (p : M.obj → M.obj → Prop)
    (d : D (M:=M) ⟨fun t : M.obj × M.obj × M.obj => push t.2.2 (push t.2.1 (push t.1 s))⟩
      (fun t => p t.2.1 t.2.2))
    (bound : ∀ x y, p x y → M.mem x a ∧ M.mem y b)
    (un : ∀ x, M.mem x a → ∃ y, p x y ∧ ∀ z, p x z → z = y) :
    ∃ f, M.Map f a b ∧ ∀ x, M.mem x a → p x (M.app f x) := by
  obtain ⟨f,h,inc⟩ := table Z a b s p d bound
  have hf : M.Map f a b := by
    apply (graph_iff Z _ _ _).mp
    constructor
    · intro z hz
      obtain ⟨x,y,e,k⟩ := inc z hz
      exact ⟨x,y,(bound _ _ k).1,e⟩
    · intro x hx
      obtain ⟨y,k,g⟩ := un x hx
      exact ⟨y,(bound _ _ k).2,(h _ _).mpr k,fun _ q => g _ ((h _ _).mp q)⟩
  exact ⟨f,hf,fun x hx => (h _ _).mp (hf.2 _ hx).2⟩

def Shift (M : Sets) (o ω b r j z : M.obj) : Prop :=
  (j = o ∧ z = b) ∨ ∃ k, M.mem k ω ∧ j = M.succ k ∧ M.atPair r k z

def Code (M : Sets) (o ω b r w : M.obj) : Prop :=
  ∀ j, M.mem j ω → ∀ z, M.atPair w j z ↔ Shift M o ω b r j z

variable {e : Env M A} {o ω b r j z w : A → M.obj}
theorem V.shift (Z : ZF M) (ho : V e o) (hw : V e ω) (hb : V e b) (hr : V e r)
    (hj : V e j) (hz : V e z) : D e (fun i => Shift M (o i) (ω i) (b i) (r i) (j i) (z i)) := by
  unfold Shift
  apply D.or ((hj.eq ho).and (hz.eq hb))
  apply D.ex
  exact ((last e).mem hw.up).and ((V.successor Z (last e) hj.up).and
    (V.atPair Z hr.up (last e) hz.up))

theorem V.code (Z : ZF M) (ho : V e o) (hw : V e ω) (hb : V e b) (hr : V e r)
    (hv : V e w) : D e (fun i => Code M (o i) (ω i) (b i) (r i) (w i)) := by
  unfold Code
  apply D.all
  apply D.imp ((last e).mem hw.up)
  apply D.all
  exact (V.atPair Z hv.up.up (last e).up (last e.up)).iff
    (V.shift Z ho.up.up hw.up.up hb.up.up hr.up.up (last e).up (last e.up))

theorem prepend (Z : ZF M) {b r : M.obj} (hb : M.mem b M.two) (hr : M.Map r M.omega M.two) :
    ∃ w, M.Map w M.omega M.two ∧ Code M M.empty M.omega b r w := by
  let s := push M.empty (push M.omega (push b (fun _ => r)))
  let e : Env M (M.obj × M.obj × M.obj) := ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have d : D e (fun v => Shift M M.empty M.omega b r v.2.1 v.2.2) :=
    V.shift Z ⟨3,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩ ⟨5,fun _ => rfl⟩ ⟨6,fun _ => rfl⟩
      ⟨1,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩
  have bound : ∀ j y, Shift M M.empty M.omega b r j y → M.mem j M.omega ∧ M.mem y M.two := by
    rintro j y (⟨rfl,rfl⟩|⟨k,hk,rfl,p⟩)
    · exact ⟨Z.infinity.1.1,hb⟩
    · rw [(value Z hr p).2]
      exact ⟨Z.infinity.1.2 _ hk,(hr.2 _ hk).1⟩
  obtain ⟨w,h,t⟩ := table Z M.omega M.two s _ d bound
  refine ⟨w,(graph_iff Z _ _ _).mp ⟨?_,?_⟩,fun _ _ => h _⟩
  · intro z hz
    obtain ⟨j,y,k,p⟩ := t z hz
    exact ⟨j,y,(bound _ _ p).1,k⟩
  · intro j hj
    rcases cases_nat Z _ hj with rfl|⟨k,hk,rfl⟩
    · refine ⟨b,hb,(h _ _).mpr (.inl ⟨rfl,rfl⟩),?_⟩
      intro z p
      rcases (h _ _).mp p with a|⟨l,_,hl,_⟩
      · exact a.2
      · exact (zero_ne_succ Z l hl).elim
    · refine ⟨_,(hr.2 _ hk).1,(h _ _).mpr (.inr ⟨k,hk,rfl,(hr.2 _ hk).2⟩),?_⟩
      intro z p
      rcases (h _ _).mp p with ⟨eq,_⟩|⟨l,_,hl,kz⟩
      · exact (zero_ne_succ Z _ eq.symm).elim
      · have E := successor_eq Z hl
        subst l
        exact (value Z hr kz).2

def ContinuousOn (M : Sets) (f C : M.obj) : Prop :=
  ∀ r, M.mem r C → ∀ n, M.mem n M.omega → ∃ m, M.mem m M.omega ∧
    ∀ x, M.mem x C → Agree M r x m → Agree M (M.app f r) (M.app f x) n

def Embeds (M : Sets) (f C : M.obj) : Prop :=
  M.Map f C C ∧ M.InjOn f C ∧ ContinuousOn M f C

def Image (M : Sets) (f C P : M.obj) : Prop :=
  ∀ y, M.mem y P ↔ ∃ r, M.mem r C ∧ M.app f r = y

def CantorCopy (M : Sets) (C P : M.obj) : Prop :=
  ∃ f, Embeds M f C ∧ Image M f C P

theorem prefix_embedding (Z : ZF M) {C b : M.obj}
    (hc : ∀ r, M.mem r C ↔ M.Map r M.omega M.two) (hb : M.mem b M.two) :
    ∃ f, Embeds M f C ∧ ∀ r, M.mem r C → M.atPair (M.app f r) M.empty b := by
  let s := push M.empty (push M.omega (push b (fun _ => C)))
  let e : Env M (M.obj × M.obj × M.obj) := ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have R : V e (fun v => v.2.1) := ⟨1,fun _ => rfl⟩
  have W : V e (fun v => v.2.2) := ⟨0,fun _ => rfl⟩
  have B : V e (fun _ => C) := ⟨6,fun _ => rfl⟩
  let p := fun r w => M.mem r C ∧ M.mem w C ∧ Code M M.empty M.omega b r w
  have d : D e (fun v => p v.2.1 v.2.2) :=
    (R.mem B).and ((W.mem B).and (V.code Z ⟨3,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩ ⟨5,fun _ => rfl⟩ R W))
  have un : ∀ r, M.mem r C → ∃ w, p r w ∧ ∀ v, p r v → v = w := by
    intro r hr
    obtain ⟨w,hw,k⟩ := prepend Z hb ((hc _).mp hr)
    refine ⟨w,⟨hr,(hc _).mpr hw,k⟩,?_⟩
    rintro v ⟨_,hv,l⟩
    have hv' := (hc _).mp hv
    apply map_ext Z hv' hw
    intro j hj
    exact (value Z hw ((k _ hj _).mpr ((l _ hj _).mp (hv'.2 _ hj).2))).2
  obtain ⟨f,hf,k⟩ := graph_of Z C C s p d (fun _ _ h => ⟨h.1,h.2.1⟩) un
  refine ⟨f,⟨hf,?_,?_⟩,fun r hr => ((k r hr).2.2 _ Z.infinity.1.1 _).mpr (.inl ⟨rfl,rfl⟩)⟩
  · intro r x hr hx eq
    have h := (hc _).mp hr
    have g := (hc _).mp hx
    apply map_ext Z h g
    intro j hj
    have sj := Z.infinity.1.2 _ hj
    have a := ((k r hr).2.2 _ sj _).mpr (.inr ⟨j,hj,rfl,(h.2 _ hj).2⟩)
    rw [eq] at a
    rcases ((k x hx).2.2 _ sj _).mp a with ⟨o,_⟩|⟨l,_,e',lx⟩
    · exact (zero_ne_succ Z _ o.symm).elim
    · have jl := successor_eq Z e'
      subst l
      exact (value Z g lx).2
  · intro r hr n hn
    refine ⟨n,hn,?_⟩
    intro x hx eq i hi z
    have hi' := nat_sub Z _ hn _ hi
    rw [(k r hr).2.2 _ hi' _,(k x hx).2.2 _ hi' _]
    apply or_congr Iff.rfl
    apply exists_congr
    intro j
    exact and_congr_right fun _ => and_congr_right fun h =>
      eq j ((nat_ord Z _ hn).1 _ hi _ (by rw [h]; exact (mem_succ Z _ _).mpr (.inr rfl))) z

end IU622
