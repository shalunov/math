import Set872

/-!
Finite-history games in an arbitrary set model.

A round has two moves. The input of the first player is the ordered pair
of the two finite histories. The second player also sees the current first
move. Every quantifier over positions, plays, strategies and payoffs is a
set-model quantifier. The recursion proof works by internal induction on
streams obeying the strategy through a given initial segment.
-/

namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

/-- Restriction of a stream to the set n of earlier rounds. -/
def Pref (n x p : V) : Prop :=
  ∀ z, M.E z p ↔ ∃ i v, M.E i n ∧ M.App x i v ∧ z = M.op i v

/-- The response history p and opponent history q are put in playing order. -/
def Pos (b : Bool) (p q w : V) :=
  if b then M.op (M.op q p) w else M.op p q

def Legal (b : Bool) (d : V) : Prop :=
  ∃ n p q w, M.E n M.N ∧ M.IsFun p n M.N ∧ M.IsFun q n M.N ∧
    M.E w M.N ∧ d = M.Pos b p q w

/-- false = first player, true = second player. -/
def Strat (b : Bool) (S : V) : Prop :=
  (∀ e, M.E e S → ∃ d v, M.Legal b d ∧ M.E v M.N ∧ e = M.op d v) ∧
  ∀ d, M.Legal b d → ∃ v, M.E v M.N ∧ M.App S d v ∧ ∀ y, M.App S d y → y = v

def Decide (b : Bool) (S o r n v : V) : Prop :=
  ∃ p q w, M.Pref n r p ∧ M.Pref n o q ∧ M.App o n w ∧ M.App S (M.Pos b p q w) v

def Good (b : Bool) (S o r n : V) : Prop :=
  ∀ i, M.E i n → ∃ v, M.App r i v ∧ M.Decide b S o r i v

def Follows (b : Bool) (S o r : V) : Prop := M.Good b S o r M.N

variable {M}

variable {X : Type u} [Context V X]

theorem FO.pref {n r p : X → V} (hn : M.Term n) (hr : M.Term r) (hp : M.Term p) :
    M.FO (fun x => M.Pref (n x) (r x) (p x)) := by
  unfold Pref App op
  apply FO.all
  apply FO.iff
  · exact .mem .last (.prev hp)
  · apply FO.ex
    apply FO.ex
    refine .and (.mem (.prev .last) (.prev (.prev (.prev hn)))) ?_
    exact .and (.mem (.pair (.pair (.prev .last) (.prev .last)) (.pair (.prev .last) .last))
      (.prev (.prev (.prev hr)))) (.eq (.prev (.prev .last))
        (.pair (.pair (.prev .last) (.prev .last)) (.pair (.prev .last) .last)))

theorem Term.pos (b : Bool) {p q w : X → V} (hp : M.Term p) (hq : M.Term q) (hw : M.Term w) :
    M.Term (fun x => M.Pos b (p x) (q x) (w x)) := by
  have hop {u v : X → V} (a : M.Term u) (d : M.Term v) :
      M.Term (fun x => M.op (u x) (v x)) := .pair (.pair a a) (.pair a d)
  cases b
  · exact hop hp hq
  · exact hop (hop hq hp) hw

theorem FO.decide (b : Bool) {S o r n v : X → V} (hS : M.Term S) (ho : M.Term o)
    (hr : M.Term r) (hn : M.Term n) (hv : M.Term v) :
    M.FO (fun x => M.Decide b (S x) (o x) (r x) (n x) (v x)) := by
  unfold Decide
  apply FO.ex
  apply FO.ex
  apply FO.ex
  apply FO.and
  · exact FO.pref (.prev (.prev (.prev hn))) (.prev (.prev (.prev hr))) (.prev (.prev .last))
  apply FO.and
  · exact FO.pref (.prev (.prev (.prev hn))) (.prev (.prev (.prev ho))) (.prev .last)
  apply FO.and
  · exact .mem (.pair (.pair (.prev (.prev (.prev hn))) (.prev (.prev (.prev hn))))
      (.pair (.prev (.prev (.prev hn))) .last)) (.prev (.prev (.prev ho)))
  · have d := Term.pos (M := M) (X := ((X × V) × V) × V) b
      (.prev (.prev .last)) (.prev .last) .last
    exact .mem (.pair (.pair d d) (.pair d (.prev (.prev (.prev hv))))) (.prev (.prev (.prev hS)))

theorem FO.good (b : Bool) {S o r n : X → V} (hS : M.Term S) (ho : M.Term o)
    (hr : M.Term r) (hn : M.Term n) :
    M.FO (fun x => M.Good b (S x) (o x) (r x) (n x)) := by
  unfold Good
  apply FO.all
  apply FO.imp
  · exact .mem .last (.prev hn)
  apply FO.ex
  apply FO.and
  · exact .mem (.pair (.pair (.prev .last) (.prev .last)) (.pair (.prev .last) .last))
      (.prev (.prev hr))
  · exact FO.decide b (.prev (.prev hS)) (.prev (.prev ho)) (.prev (.prev hr)) (.prev .last) .last

theorem FO.follows (b : Bool) {S o r : X → V}
    (hS : M.Term S) (ho : M.Term o) (hr : M.Term r) :
    M.FO (fun x => M.Follows b (S x) (o x) (r x)) :=
  FO.good b hS ho hr .c

namespace Model
variable (h : M.Model)

def AD : Prop :=
  let R := h.space M.N M.N
  ∀ W, M.Sub W (h.prod R R) →
    (∃ S, M.Strat false S ∧ ∀ x, M.E x R → ∀ y, M.E y R →
      M.Follows false S y x → M.App W x y) ∨
    (∃ S, M.Strat true S ∧ ∀ x, M.E x R → ∀ y, M.E y R →
      M.Follows true S x y → ¬ M.App W x y)

include h

theorem nat_ind (P : V → Prop) (hP : M.FO P) (z : P M.zero)
    (s : ∀ n, M.E n M.N → P n → P (M.succ n)) {n} (hn : M.E n M.N) : P n := by
  obtain ⟨a, ha⟩ := h.sep M.N P hP
  have ha' : M.Ind a := by
    refine ⟨(ha _).mpr ⟨h.ind.1, z⟩, ?_⟩
    intro m hm
    obtain ⟨hm',pm⟩ := (ha _).mp hm
    exact (ha _).mpr ⟨h.ind.2 m hm', s m hm' pm⟩
  exact ((ha _).mp (h.least ha' _ hn)).2

theorem nat_props {n : V} (hn : M.E n M.N) :
    M.Sub n M.N ∧ ∀ i, M.E i n → M.Sub i n := by
  refine h.nat_ind (fun n => M.Sub n M.N ∧ ∀ i, M.E i n → M.Sub i n) ?_ ?_ ?_ hn
  · unfold Sub
    zf_form
  · exact ⟨fun _ he => (h.empty he).elim, fun _ he => (h.empty he).elim⟩
  · rintro n hn ⟨hs,ht⟩
    constructor
    · intro i hi
      exact (h.succ.mp hi).elim (hs _) (fun e => e.symm ▸ hn)
    · intro i hi k hk
      apply h.succ.mpr
      left
      rcases h.succ.mp hi with h'|rfl
      · exact ht _ h' _ hk
      · exact hk

theorem nonmem_self {n : V} : ¬ M.E n n := by
  intro hn
  have hp : M.E n (M.pair n n) := h.pair.mpr (.inl rfl)
  obtain ⟨i, hi, hd⟩ := h.foundation ⟨_,hp⟩
  have e := (h.pair.mp hi).elim id id
  exact hd n (e.symm ▸ hn) hp

variable {b : Bool} {n i j S o r s o' r' p q v w : V}

theorem pref_exists (hn : M.E n M.N) (hr : M.E r (h.space M.N M.N)) :
    ∃ p, M.Pref n r p ∧ M.IsFun p n M.N := by
  have fr := h.space_iff.mp hr
  obtain ⟨p, fp, hp⟩ := h.function n M.N (fun x y => M.App r x y) (by zf_form)
    (fun x hx => by
      obtain ⟨y,hy,fy,uy⟩ := fr.2 _ ((h.nat_props hn).1 _ hx)
      exact ⟨y,hy,fy,fun z _ hz => uy z hz⟩)
  refine ⟨p,?_,fp⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,y,hx,_,rfl⟩ := fp.1 _ hz
    exact ⟨x,y,hx,((hp _ _).mp hz).2.2,rfl⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact (hp _ _).mpr ⟨hx,(h.app_mem fr hy).2,hy⟩

theorem pref_unique (hp : M.Pref n r p) (hq : M.Pref n r q) : p = q :=
  h.ext fun z => (hp z).trans (hq z).symm

theorem pref_fun (hn : M.E n M.N) (hr : M.E r (h.space M.N M.N))
    (hp : M.Pref n r p) : M.IsFun p n M.N := by
  obtain ⟨q,hq,fq⟩ := h.pref_exists hn hr
  exact h.pref_unique hq hp ▸ fq

omit h in
theorem pref_transfer (he : ∀ i, M.E i n → ∀ v, M.App r i v ↔ M.App s i v)
    (hp : M.Pref n r p) : M.Pref n s p := by
  intro z
  rw [hp z]
  constructor
  · rintro ⟨i,v,hi,hv,rfl⟩
    exact ⟨i,v,hi,(he i hi v).mp hv,rfl⟩
  · rintro ⟨i,v,hi,hv,rfl⟩
    exact ⟨i,v,hi,(he i hi v).mpr hv,rfl⟩

omit h in
theorem decide_transfer (he : ∀ i, M.E i n → ∀ v, M.App r i v ↔ M.App s i v)
    (hd : M.Decide b S o r n v) : M.Decide b S o s n v := by
  obtain ⟨p,q,w,hp,hq,ho,hs⟩ := hd
  exact ⟨p,q,w,pref_transfer he hp,hq,ho,hs⟩

theorem decide_exists (hS : M.Strat b S) (ho : M.E o (h.space M.N M.N))
    (hr : M.E r (h.space M.N M.N)) (hn : M.E n M.N) :
    ∃ v, M.E v M.N ∧ M.Decide b S o r n v := by
  obtain ⟨p,hp,fp⟩ := h.pref_exists hn hr
  obtain ⟨q,hq,fq⟩ := h.pref_exists hn ho
  obtain ⟨w,hw,ow,_⟩ := (h.space_iff.mp ho).2 n hn
  obtain ⟨v,hv,sv,_⟩ := hS.2 (M.Pos b p q w) ⟨n,p,q,w,hn,fp,fq,hw,rfl⟩
  exact ⟨v,hv,p,q,w,hp,hq,ow,sv⟩

theorem decide_unique (hS : M.Strat b S) (ho : M.E o (h.space M.N M.N))
    (hr : M.E r (h.space M.N M.N)) (hn : M.E n M.N)
    (dv : M.Decide b S o r n v) (dw : M.Decide b S o r n w) : v = w := by
  obtain ⟨p,q,x,hp,hq,hx,sv⟩ := dv
  obtain ⟨p',q',x',hp',hq',hx',sw⟩ := dw
  rw [h.pref_unique hp' hp, h.pref_unique hq' hq, h.app_unique (h.space_iff.mp ho) hx' hx] at sw
  obtain ⟨_,_,_,un⟩ := hS.2 (M.Pos b p q x)
    ⟨n,p,q,x,hn,h.pref_fun hn hr hp,h.pref_fun hn ho hq,(h.app_mem (h.space_iff.mp ho) hx).2,rfl⟩
  exact (un _ sv).trans (un _ sw).symm

theorem first_move (hS : M.Strat false S) (hr : M.E r (h.space M.N M.N))
    (hr' : M.E r' (h.space M.N M.N)) (f : M.Follows false S o r)
    (f' : M.Follows false S o' r') (hi : M.App r M.zero i) (hj : M.App r' M.zero j) : i = j := by
  have hz := h.ind.1
  obtain ⟨v,hv,p,q,_,hp,hq,_,sv⟩ := f _ hz
  obtain ⟨w,hw,p',q',_,hp',hq',_,sw⟩ := f' _ hz
  have pe {s p} (a : M.Pref M.zero s p) : p = M.zero := by
    apply h.ext
    intro e
    constructor
    · intro he
      obtain ⟨_,_,ha,_⟩ := (a _).mp he
      exact (h.empty ha).elim
    · exact fun he => (h.empty he).elim
  have e : M.IsFun M.zero M.zero M.N :=
    ⟨fun _ he => (h.empty he).elim,fun _ he => (h.empty he).elim⟩
  rw [pe hp,pe hq] at sv
  rw [pe hp',pe hq'] at sw
  obtain ⟨_,_,_,un⟩ := hS.2 (M.op M.zero M.zero)
    ⟨M.zero,M.zero,M.zero,M.zero,hz,e,e,hz,rfl⟩
  exact (h.app_unique (h.space_iff.mp hr) hi hv).trans ((un _ sv).trans
    ((un _ sw).symm.trans (h.app_unique (h.space_iff.mp hr') hw hj)))

theorem patch_stream (hr : M.E r (h.space M.N M.N))
    (hn : M.E n M.N) (hv : M.E v M.N) :
    ∃ s, M.E s (h.space M.N M.N) ∧ M.App s n v ∧
      ∀ i, M.E i n → ∀ w, M.App r i w ↔ M.App s i w := by
  let P := fun i w => (i = n ∧ w = v) ∨ (¬ i = n) ∧ M.App r i w
  have fr := h.space_iff.mp hr
  have total : ∀ i, M.E i M.N → ∃ w, M.E w M.N ∧ P i w ∧ ∀ y, M.E y M.N → P i y → y = w := by
    intro i hi
    by_cases e : i = n
    · refine ⟨v,hv,.inl ⟨e,rfl⟩,?_⟩
      rintro y _ (⟨_,hy⟩|⟨hy,_⟩)
      · exact hy
      · exact (hy e).elim
    · obtain ⟨x,hx,rx,ux⟩ := fr.2 i hi
      refine ⟨x,hx,.inr ⟨e,rx⟩,?_⟩
      rintro y _ (⟨hy,_⟩|⟨_,hy⟩)
      · exact (e hy).elim
      · exact ux _ hy
  obtain ⟨s, fs, hs⟩ := h.function M.N M.N P (by unfold P; zf_form) total
  refine ⟨s,h.space_iff.mpr fs,(hs _ _).mpr ⟨hn,hv,.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro i hi w
  have e : i ≠ n := fun ei => h.nonmem_self (ei ▸ hi)
  constructor
  · intro hw
    exact (hs _ _).mpr ⟨(h.nat_props hn).1 i hi,(h.app_mem fr hw).2,.inr ⟨e,hw⟩⟩
  · intro sw
    rcases ((hs _ _).mp sw).2.2 with ⟨ee,_⟩|⟨_,rw⟩
    · exact (e ee).elim
    · exact rw

theorem good_exists (hS : M.Strat b S) (ho : M.E o (h.space M.N M.N))
    (hn : M.E n M.N) : ∃ r, M.E r (h.space M.N M.N) ∧ M.Good b S o r n := by
  refine h.nat_ind (fun n => ∃ r, M.E r (h.space M.N M.N) ∧ M.Good b S o r n) ?_ ?_ ?_ hn
  · apply FO.ex
    apply FO.and
    · exact .mem .last .c
    · exact FO.good b .c .c .last (.prev .root)
  · exact ⟨o,ho,fun _ hi => (h.empty hi).elim⟩
  · rintro n hn ⟨r,hr,gr⟩
    obtain ⟨v,hv,dv⟩ := h.decide_exists hS ho hr hn
    obtain ⟨s,hs,sv,e⟩ := h.patch_stream hr hn hv
    refine ⟨s,hs,?_⟩
    intro i hi
    rcases h.succ.mp hi with h'|rfl
    · obtain ⟨w,rw,dw⟩ := gr _ h'
      exact ⟨w,(e i h' w).mp rw,
        decide_transfer (fun k hk => e k ((h.nat_props hn).2 _ h' _ hk)) dw⟩
    · exact ⟨v,sv,decide_transfer e dv⟩

omit h in
theorem good_sub {m : V} (hm : M.Sub m n) (gr : M.Good b S o r n) : M.Good b S o r m :=
  fun i hi => gr i (hm i hi)

theorem good_agree (hS : M.Strat b S) (ho : M.E o (h.space M.N M.N))
    (hr : M.E r (h.space M.N M.N)) (hs : M.E s (h.space M.N M.N)) (hn : M.E n M.N) :
    M.Good b S o r n → M.Good b S o s n →
      ∀ i, M.E i n → ∀ v, M.App r i v ↔ M.App s i v := by
  refine h.nat_ind (fun n => M.Good b S o r n → M.Good b S o s n →
    ∀ i, M.E i n → ∀ v, M.App r i v ↔ M.App s i v) ?_ ?_ ?_ hn
  · apply FO.imp
    · exact FO.good b .c .c .c .root
    apply FO.imp
    · exact FO.good b .c .c .c .root
    zf_form
  · exact fun _ _ _ hi => (h.empty hi).elim
  · intro n hn ih gr gs i hi v
    have inc : M.Sub n (M.succ n) := fun _ hk => h.succ.mpr (.inl hk)
    have e := ih (good_sub inc gr) (good_sub inc gs)
    rcases h.succ.mp hi with h'|rfl
    · exact e i h' v
    · obtain ⟨x,rx,dx⟩ := gr _ hi
      obtain ⟨y,sy,dy⟩ := gs _ hi
      have exy := h.decide_unique hS ho hs hn (decide_transfer e dx) dy
      subst y
      constructor
      · intro rv
        exact h.app_unique (h.space_iff.mp hr) rx rv ▸ sy
      · intro sv
        exact h.app_unique (h.space_iff.mp hs) sy sv ▸ rx

/-- Existence and uniqueness are proved for an arbitrary internal opponent stream.
The graph of the answer is formed by separation using internally finite approximants. -/
theorem response (hS : M.Strat b S) (ho : M.E o (h.space M.N M.N)) :
    ∃ r, M.E r (h.space M.N M.N) ∧ M.Follows b S o r ∧
      ∀ s, M.E s (h.space M.N M.N) → M.Follows b S o s → s = r := by
  let R := h.space M.N M.N
  let P := fun i v => ∃ r, M.E r R ∧ M.Good b S o r (M.succ i) ∧ M.App r i v
  have defP : M.FO (fun z : V × V => P z.1 z.2) := by
    unfold P
    apply FO.ex
    apply FO.and
    · exact .mem .last .c
    apply FO.and
    · exact FO.good b .c .c .last (Term.succ (.prev (.prev .root)))
    · zf_form
  have total : ∀ i, M.E i M.N → ∃ v, M.E v M.N ∧ P i v ∧ ∀ w, M.E w M.N → P i w → w = v := by
    intro i hi
    obtain ⟨r,hr,gr⟩ := h.good_exists hS ho (h.ind.2 _ hi)
    obtain ⟨v,hv,rv,uv⟩ := (h.space_iff.mp hr).2 i hi
    refine ⟨v,hv,⟨r,hr,gr,rv⟩,?_⟩
    rintro w _ ⟨s,hs,gs,sw⟩
    exact uv w ((h.good_agree hS ho hs hr (h.ind.2 _ hi) gs gr i
      (h.succ.mpr (.inr rfl)) w).mp sw)
  obtain ⟨f,ff,hf⟩ := h.function M.N M.N P defP total
  have rf := h.space_iff.mpr ff
  have follows : M.Follows b S o f := by
    intro i hi
    obtain ⟨r,hr,gr⟩ := h.good_exists hS ho (h.ind.2 _ hi)
    obtain ⟨v,rv,dv⟩ := gr i (h.succ.mpr (.inr rfl))
    have fr := h.space_iff.mp hr
    refine ⟨v,(hf _ _).mpr ⟨hi,(h.app_mem fr rv).2,r,hr,gr,rv⟩,?_⟩
    refine decide_transfer ?_ dv
    intro k hk w
    have kn := (h.nat_props hi).1 k hk
    have sub : M.Sub (M.succ k) (M.succ i) := by
      intro l hl
      apply h.succ.mpr
      left
      rcases h.succ.mp hl with he|rfl
      · exact (h.nat_props hi).2 _ hk _ he
      · exact hk
    have step : ∀ y, M.App r k y → M.App f k y := fun y ry =>
      (hf _ _).mpr ⟨kn,(h.app_mem fr ry).2,r,hr,good_sub sub gr,ry⟩
    refine ⟨step w,?_⟩
    intro fw
    obtain ⟨y,_,ry,_⟩ := fr.2 k kn
    exact h.app_unique ff (step y ry) fw ▸ ry
  refine ⟨f,rf,follows,?_⟩
  intro s hs fs
  apply h.fun_ext (h.space_iff.mp hs) ff
  intro i hi v sv
  have hi' := h.ind.2 _ hi
  have sub := (h.nat_props hi').1
  exact (h.good_agree hS ho hs rf hi' (good_sub sub fs) (good_sub sub follows)
    i (h.succ.mpr (.inr rfl)) v).mp sv

end Model
end IU872.ZF.Ops
