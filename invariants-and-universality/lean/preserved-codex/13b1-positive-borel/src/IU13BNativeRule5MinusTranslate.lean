import IU13BNativeRule5FrozenCompiler
import IU13BNativeRule5RegisterFramePrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 65000000
set_option maxRecDepth 9000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope.Minus
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {P Raw k U H S T F m Par Var Global e l i a b : V.obj}

def Agree (V : ZFCModel.{0}) (Ω F c g f : V.obj) :=
  ∀ j, V.mem j Ω → V.atPair F c j → ∀ x, V.atPair g j x ↔ V.atPair f j x

def Prog (V : ZFCModel.{0}) (Ω z Raw k e n : V.obj) :=
  V.mem n Ω ∧ V.mem (raw V e k z) Raw ∧ ∀ t i j, edge V e t i j → V.mem i n

def Compile (V : ZFCModel.{0}) (Ω z Raw k U H S T F m c : V.obj) :=
  ∀ e n, Prog V Ω z Raw k e n → ∃ a d i, Prog V Ω z Raw k a d ∧
    V.sub n d ∧ Extends V e n a ∧ V.mem i d ∧
    ∀ E r, Prog V Ω z Raw k E r → Extends V a d E →
      (∀ g f, V.Map g Ω U → V.Map f Ω H → Agree V Ω F c g f →
        (V.atPair S (Frame.packet V E k i m) g ↔ V.atPair T (V.ordered c m) f)) ∧
      ∀ j, V.mem j Ω → V.atPair F (raw V E k i) j → V.atPair F c j

abbrev C (V : ZFCModel.{0}) (Raw k U H S T F m e l i : V.obj) :=
  Compile V V.omega V.empty Raw k U H S T F m (raw V e l i)

def Eval (V : ZFCModel.{0}) (Raw H T m Par Var Global : V.obj) :=
  ∀ e l i g, V.mem (raw V e l i) Raw → V.Map g V.omega H →
    (V.atPair T (Frame.packet V e l i m) g ↔ literalEval V H Par Var Global T e l i m g)

theorem imp (R : Rows V P Raw k U S F m Var Global)
    (ev : Eval V Raw H T m Par Var Global) (free : RawFree V Raw Var F)
    (cr : V.mem (raw V e l i) Raw) (src : Row V e i (Bit (V:=V) (tag V 5) (tag V 6) a b))
    (ca : C V Raw k U H S T F m e l a) (cb : C V Raw k U H S T F m e l b) :
    C V Raw k U H S T F m e l i := by
  have ea := (src _ _).mpr (.inl ⟨rfl,rfl⟩)
  have eb := (src _ _).mpr (.inr ⟨rfl,rfl⟩)
  have fa (j) (jw : V.mem j V.omega) (fj : V.atPair F (raw V e l a) j) :=
    (free.2 _ _ cr jw).mpr (.inr (.inl ⟨_,raw_successor R.sy cr ea,.inl
      (root_child_iff.mpr ⟨_,rfl,ea⟩),fj⟩))
  have fb (j) (jw : V.mem j V.omega) (fj : V.atPair F (raw V e l b) j) :=
    (free.2 _ _ cr jw).mpr (.inr (.inl ⟨_,raw_successor R.sy cr eb,.inr
      (root_child_iff.mpr ⟨_,rfl,eb⟩),fj⟩))
  intro x n p
  obtain ⟨A,y,r,am,nm,ex,im,ra⟩ := ca x n p
  obtain ⟨B,u,j,bu,mu,ab,ju,rb⟩ := cb A y am
  have iu := mu _ im
  obtain ⟨D,c,bc,row⟩ := append R.sy R.ident bu (tag_nat V 5) (tag_nat V 6)
    (V.omega_ord.1 _ bu.1 _ iu) (V.omega_ord.1 _ bu.1 _ ju) (literal_masks V).2.2.2.1
    (fun eq => (absurd (tag_inj eq) (by decide))) (fun _ => iu) (fun _ => ju)
  refine ⟨D,_,u,c,fun _ z => succ_sub V _ _ (mu _ (nm _ z)),
    extend_twice nm ex (extend_twice mu ab bc),succ_here V _,?_⟩
  intro E d g x
  obtain ⟨t,f⟩ := R.imp E u r j (root R.sy R.ident g bu.1)
    (fun s d => (x _ (succ_here V u) s d).trans (row s d))
  have be := extend_twice (succ_sub V _) bc x
  obtain ⟨t1,f1⟩ := ra E d g (extend_twice mu ab be)
  obtain ⟨t2,f2⟩ := rb E d g be
  refine ⟨?_,fun d dw h => (f d dw h).elim (fun q => fa d dw (f1 d dw q))
    (fun q => fb d dw (f2 d dw q))⟩
  intro g h gm hm ag
  refine (t _ gm).trans ((imp_congr (t1 _ _ gm hm (fun j jw q => ag _ jw (fa j jw q)))
    (t2 _ _ gm hm (fun j jw q => ag _ jw (fb j jw q)))).trans ?_)
  refine Iff.trans ?_ (ev _ _ _ _ cr hm).symm
  unfold Row at src
  simp [literalEval,src,Bit,tag_eq,Frame.packet]

theorem all (R : Rows V P Raw k U S F m Var Global)
    (ev : Eval V Raw H T m Par Var Global) (free : RawFree V Raw Var F)
    (sub : V.sub H U)
    (guard : Emits V Raw k U S F m (fun g => V.mem (V.app g V.empty) H) (fun j => j = V.empty))
    (cr : V.mem (raw V e l i) Raw) (src : Row V e i (Bit (V:=V) (tag V 7) (tag V 7) a a))
    (ca : C V Raw k U H S T F m e l a) :
    C V Raw k U H S T F m e l i := by
  have ea := (src _ _).mpr (.inl ⟨rfl,rfl⟩)
  have fa (j) (jw : V.mem j V.omega) (fj : V.atPair F (raw V e l a) (V.succ j)) :=
    (free.2 _ _ cr jw).mpr (.inr (.inr ⟨_,raw_successor R.sy cr ea,V.succ j,V.laws.infinity.1.2 _ jw,
      root_child_iff.mpr ⟨_,rfl,ea⟩,rfl,fj⟩))
  intro x n p
  obtain ⟨A,y,r,am,nm,ex,im,ra⟩ := guard x n p
  obtain ⟨B,u,j,bu,mu,ab,ju,rb⟩ := ca A y am
  have iu := mu _ im
  obtain ⟨D,c,bc,row⟩ := append R.sy R.ident bu (tag_nat V 5) (tag_nat V 6)
    (V.omega_ord.1 _ bu.1 _ iu) (V.omega_ord.1 _ bu.1 _ ju) (literal_masks V).2.2.2.1
    (fun eq => (absurd (tag_inj eq) (by decide))) (fun _ => iu) (fun _ => ju)
  obtain ⟨L,lm,dl,last⟩ := append R.sy R.ident c (tag_nat V 7) (tag_nat V 7)
    bu.1 bu.1 (literal_masks V).2.2.2.2 (fun _ => rfl)
    (fun _ => succ_here V _) (fun _ => succ_here V _)
  refine ⟨L,_,_,lm,fun _ z => succ_sub V _ _ (succ_sub V _ _ (mu _ (nm _ z))),
    extend_twice nm ex (extend_twice mu ab (extend_twice (succ_sub V _) bc dl)),succ_here V _,?_⟩
  intro E d g z
  obtain ⟨un,uf⟩ := R.all E _ u (root R.sy R.ident g c.1)
    (fun s d => (z _ (succ_here V _) s d).trans (last s d))
  have x' := extend_twice (succ_sub V _) dl z
  obtain ⟨t,f⟩ := R.imp E u r j (root R.sy R.ident g bu.1)
    (fun s d => (x' _ (succ_here V u) s d).trans (row s d))
  have be := extend_twice (succ_sub V _) bc x'
  obtain ⟨t1,f1⟩ := ra E d g (extend_twice mu ab be)
  obtain ⟨t2,f2⟩ := rb E d g be
  constructor
  · intro g h gm hm ag
    refine (un _ gm).trans (Iff.trans ?_ (ev _ _ _ _ cr hm).symm)
    unfold Row at src
    simp only [literalEval,src,Bit,tag_eq]
    simp
    have cmp {x p q} (pm : V.Map p V.omega U) (qm : V.Map q V.omega H)
        (gp : Shift V g p x) (hq : Shift V h q x) :
        V.atPair S (Frame.packet V E k j m) p ↔ V.atPair T (Frame.packet V e l a m) q := by
      apply t2 _ _ pm qm
      intro j jw fj y
      have eq : V.app p j = V.app q j := by
        rcases V.pred _ jw with rfl|⟨i,iw,rfl⟩
        · exact (map_at pm gp.1).trans (map_at qm hq.1).symm
        rw [map_at pm (gp.2 _ iw),map_at qm (hq.2 _ iw)]
        exact (map_at hm ((ag _ iw (fa _ iw fj) _).mp (gm.2 _ iw).2)).symm
      exact ⟨fun r => (eq.symm.trans (map_at pm r)) ▸ (qm.2 _ jw).2,
        fun r => (eq.trans (map_at qm r)) ▸ (pm.2 _ jw).2⟩
    constructor
    · intro up x xh
      obtain ⟨p,pm,gp,hp⟩ := up x (sub _ xh)
      obtain ⟨q,qm,hq⟩ := shift_exists hm xh
      refine ⟨q,qm,hq,(cmp pm qm gp hq).mp (((t _ pm).mp hp) ((t1 _ pm).mpr ?_))⟩
      change V.mem (V.app p V.empty) H
      rwa [map_at pm gp.1]
    · intro lo x xu
      obtain ⟨p,pm,gp⟩ := shift_exists gm xu
      refine ⟨p,pm,gp,(t _ pm).mpr (fun test => ?_)⟩
      have xh := (t1 _ pm).mp test
      change V.mem (V.app p V.empty) H at xh
      rw [map_at pm gp.1] at xh
      obtain ⟨q,qm,hq,hb⟩ := lo _ xh
      exact (cmp pm qm gp hq).mpr hb
  intro i iw fi
  have sw := V.laws.infinity.1.2 _ iw
  exact (f _ sw (uf _ iw fi)).elim (fun b => (V.succ_ne i (f1 _ sw b)).elim)
    (fun b => fa _ iw (f2 _ sw b))

theorem atom (R : Rows V P Raw k U S F m Var Global)
    (ev : Eval V Raw H T m Par Var Global) (up : Eval V Raw U S m Par Var Global)
    (free : RawFree V Raw Var F) (cr : V.mem (raw V e l i) Raw)
    {r s : Nat} (h : (r = 0 ∧ s = 1) ∨ (r = 2 ∧ s = 3) ∨ (r = 4 ∧ s = 4))
    (mask : V.mem (V.pair (tag V r) (tag V s)) (masks V))
    (src : Row V e i (Bit (V:=V) (tag V r) (tag V s) a b)) :
    C V Raw k U H S T F m e l i := by
  have ea := (src _ _).mpr (.inl ⟨rfl,rfl⟩)
  have eb := (src _ _).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨em,_,_,_,gr⟩ := decode_raw R.sy cr
  have aw := (edge_bounds R.sy.1 em ea).2.2
  have bw := (edge_bounds R.sy.1 em eb).2.2
  have ab (eq : tag V r = tag V s) := gr.1 _ _ _ _ (tag_nat V s) (eq ▸ ea) eb
  intro x n p
  obtain ⟨A,am,ex,row⟩ := append R.sy R.ident p (tag_nat V r) (tag_nat V s) aw bw mask
    ab (fun tc => (small_tag (by omega) tc).elim) (fun tc => (small_tag (by omega) tc).elim)
  refine ⟨A,_,_,am,succ_sub V _,ex,succ_here V _,?_⟩
  intro E d pr z
  have nr := root R.sy R.ident pr p.1
  have dst : Row V E n (Bit (V:=V) (tag V r) (tag V s) a b) :=
    fun t j => (z _ (succ_here V _) t j).trans (row t j)
  have fr {t j d} (lt : V.mem t (tag V 5)) (ed : edge V e t i d)
      (jw : V.mem j V.omega) (v : V.atPair Var d j) :=
    (free.2 _ _ cr jw).mpr (.inl ⟨t,lt,d,(edge_bounds R.sy.1 em ed).2.2,root_operand_iff.mpr ed,v⟩)
  unfold Row at src dst
  constructor
  · intro g f gm fm ag
    have rd {t d} (lt : V.mem t (tag V 5)) (ed : edge V e t i d) (y) :
        Read V Var m Global g d y ↔ Read V Var m Global f d y := by
      refine or_congr ?_ Iff.rfl
      exact exists_congr fun j => and_congr_right fun v =>
        ⟨fun gy => (ag j (pair_domain gm gy).1 (fr lt ed (pair_domain gm gy).1 v) _).mp gy,
         fun fy => (ag j (pair_domain fm fy).1 (fr lt ed (pair_domain fm fy).1 v) _).mpr fy⟩
    have ra := rd (tag_lt.mpr (by omega)) ea
    have rb := rd (tag_lt.mpr (by omega)) eb
    refine (up _ _ _ _ nr gm).trans (Iff.trans ?_ (ev _ _ _ _ cr fm).symm)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [literalEval,src,dst,Bit,tag_eq,ra,rb]
    · simp [literalEval,src,dst,Bit,tag_eq,ra,rb]
    · have eq := ab rfl
      subst b
      simp [literalEval,src,dst,Bit,tag_eq,ra]
  intro j jw fj
  rcases slot_step free nr jw fj with ⟨t,d,lt,ed,v⟩|⟨u,q,_⟩|⟨u,q,_⟩
  · exact fr lt ((src _ _).mpr ((dst _ _).mp ed)) jw v
  · simp [dst,Bit,tag_eq] at q
    omega
  · simp [dst,Bit,tag_eq] at q
    omega

theorem step (R : Rows V P Raw k U S F m Var Global)
    (ev : Eval V Raw H T m Par Var Global) (up : Eval V Raw U S m Par Var Global)
    (free : RawFree V Raw Var F) (sub : V.sub H U)
    (guard : Emits V Raw k U S F m (fun g => V.mem (V.app g V.empty) H) (fun j => j = V.empty))
    (cr : V.mem (raw V e l i) Raw)
    (ih : ∀ j, V.mem j V.omega → V.mem (V.app l j) (V.app l i) → C V Raw k U H S T F m e l j) :
    C V Raw k U H S T F m e l i := by
  obtain ⟨em,lm,iw,rk,gr⟩ := decode_raw R.sy cr
  obtain ⟨z,mz,tz⟩ := gr.2 _ iw
  have pair {r s : Nat} (hz : z = V.pair (tag V r) (tag V s)) :
      ∃ a b, Row V e i (Bit (V:=V) (tag V r) (tag V s) a b) := by
    rw [hz] at tz
    obtain ⟨a,ea⟩ := (tz _ (tag_nat V r)).mpr ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    obtain ⟨b,eb⟩ := (tz _ (tag_nat V s)).mpr ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    refine ⟨a,b,fun t j => ⟨fun ed => ?_,?_⟩⟩
    · have tw := (edge_bounds R.sy.1 em ed).1
      rcases (V.laws.pair_spec _ _ _).mp ((tz _ tw).mp ⟨_,ed⟩) with rfl|rfl
      · exact .inl ⟨rfl,gr.1 _ _ _ _ tw ed ea⟩
      · exact .inr ⟨rfl,gr.1 _ _ _ _ tw ed eb⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> assumption
  have go {t j} (ed : edge V e t i j) (tc : V.mem t (child V)) :=
    let jw := (edge_bounds R.sy.1 em ed).2.2
    ih _ jw (rk _ _ _ _ _ tc ed (lm.2 _ iw).2 (lm.2 _ jw).2)
  have mask := mz
  obtain ⟨u,h,mzu⟩ := (V.laws.union_spec _ _).mp mz
  obtain ⟨v,vm,uv⟩ := (V.laws.union_spec _ _).mp h
  rcases (V.laws.pair_spec _ _ _).mp vm with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp uv with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp mzu with rfl|eq
      · have row : Row V e i (fun _ _ => False) := fun _ _ =>
          ⟨fun ed => V.laws.empty_spec _ ((tz _ (edge_bounds R.sy.1 em ed).1).mp ⟨_,ed⟩),
          False.elim⟩
        intro x n p
        obtain ⟨A,y,j,am,nm,ex,im,ra⟩ := emit_bot R x n p
        refine ⟨A,y,j,am,nm,ex,im,fun E d pr z => ?_⟩
        obtain ⟨t,f⟩ := ra E d pr z
        refine ⟨fun g h gm hm _ => (t _ gm).trans (Iff.trans ?_ (ev _ _ _ _ cr hm).symm),
          fun j jw b => (f j jw b).elim⟩
        unfold Row at row
        simp [literalEval,row]
      obtain ⟨a,b,r⟩ := pair eq
      exact atom R ev up free cr (.inl ⟨rfl,rfl⟩) (eq ▸ mask) r
    rcases (V.laws.pair_spec _ _ _).mp mzu with eq|eq
    · obtain ⟨a,b,r⟩ := pair eq
      exact atom R ev up free cr (.inr (.inl ⟨rfl,rfl⟩)) (eq ▸ mask) r
    obtain ⟨a,b,r⟩ := pair (r:=4) (s:=4) eq
    rw [eq] at mask
    exact atom R ev up free cr (.inr (.inr ⟨rfl,rfl⟩)) mask r
  have uv' := ((V.laws.pair_spec _ _ _).mp uv).elim id id
  rw [uv'] at mzu
  rcases (V.laws.pair_spec _ _ _).mp mzu with eq|eq
  · obtain ⟨a,b,r⟩ := pair eq
    have l : V.mem (V.pair (tag V 5) (tag V 6))
        (V.pair (V.pair (tag V 5) (tag V 6)) (V.singleton (tag V 7))) :=
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)
    exact imp R ev free cr r
      (go ((r _ _).mpr (.inl ⟨rfl,rfl⟩)) ((V.laws.union_spec _ _).mpr
        ⟨_,l,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩))
      (go ((r _ _).mpr (.inr ⟨rfl,rfl⟩)) ((V.laws.union_spec _ _).mpr
        ⟨_,l,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩))
  obtain ⟨a,b,r⟩ := pair (r:=7) (s:=7) eq
  have ea := (r _ _).mpr (.inl ⟨rfl,rfl⟩)
  have ab := gr.1 _ _ _ _ (tag_nat V 7) ea ((r _ _).mpr (.inr ⟨rfl,rfl⟩))
  subst b
  exact all R ev free sub guard cr r (go ea ((V.laws.union_spec _ _).mpr
    ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩))
private theorem dRaw (a b c d : Nat) :
    V.D (fun s => V.mem (raw V (s a) (s b) (s c)) (s d)) := by
  have h : V.D (fun s => ∃ x, x = V.ordered (s a) (s b) ∧ V.atPair (s d) x (s c)) :=
    by sets16410
  exact h.congr fun _ => ⟨by rintro ⟨_,rfl,t⟩; exact t,fun t => ⟨_,rfl,t⟩⟩

private theorem dFree (a b c d j : Nat) :
    V.D (fun s => V.atPair (s d) (raw V (s a) (s b) (s c)) (s j)) := by
  have h : V.D (fun s => ∃ x y, x = V.ordered (s a) (s b) ∧ y = V.ordered x (s c) ∧
    V.atPair (s d) y (s j)) := by sets16410
  exact h.congr fun _ => ⟨by rintro ⟨_,_,rfl,rfl,t⟩; exact t,fun t => ⟨_,_,rfl,rfl,t⟩⟩

private theorem dPacket (a b c d j m : Nat) :
    V.D (fun s => V.atPair (s d) (Frame.packet V (s a) (s b) (s c) (s m)) (s j)) := by
  have h : V.D (fun s => ∃ x y z, x = V.ordered (s a) (s b) ∧ y = V.ordered x (s c) ∧
    z = V.ordered y (s m) ∧ V.atPair (s d) z (s j)) := by sets16410
  exact h.congr fun _ => ⟨by rintro ⟨_,_,_,rfl,rfl,rfl,t⟩; exact t,
    fun t => ⟨_,_,_,rfl,rfl,rfl,t⟩⟩


private def Stage (V : ZFCModel.{0}) (Ω z Raw k U H S T F m e l n : V.obj) :=
  ∀ i, V.mem i Ω → ∀ j, V.atPair l i j → V.mem j n →
    Compile V Ω z Raw k U H S T F m (raw V e l i)

private theorem dStage :
    V.D (fun s => Stage V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 12) (s 0)) := by
  unfold Stage Compile Prog Extends edge Agree
  repeat first | apply dRaw | apply dPacket | apply dFree | apply D.atom | apply D.atPair | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

theorem translate (R : Rows V P Raw k U S F m Var Global)
    (ev : Eval V Raw H T m Par Var Global) (up : Eval V Raw U S m Par Var Global)
    (free : RawFree V Raw Var F) (sub : V.sub H U)
    (guard : Emits V Raw k U S F m (fun g => V.mem (V.app g V.empty) H) (fun j => j = V.empty))
    (cr : V.mem (raw V e l i) Raw) :
    C V Raw k U H S T F m e l i := by
  obtain ⟨em,lm,iw,rk,gr⟩ := decode_raw R.sy cr
  let args := push V.omega (push V.empty (push Raw (push k (push U (push H
    (push S (push T (push F (push m (push e (V.env l)))))))))))
  have h : Stage V V.omega V.empty Raw k U H S T F m e l (V.succ (V.app l i)) := by
    refine V.induct args _ dStage ?_ ?_ _ (V.laws.infinity.1.2 _ (lm.2 _ iw).1)
    · exact fun _ _ _ _ jo => (V.laws.empty_spec _ jo).elim
    intro n nw prev
    change Stage V V.omega V.empty Raw k U H S T F m e l n at prev
    change Stage V V.omega V.empty Raw k U H S T F m e l (V.succ n)
    intro r rw j lj jn
    rcases (V.mem_succ _ _).mp jn with jn|rfl
    · exact prev r rw _ lj jn
    apply step R ev up free sub guard ((R.sy.2 _).mpr ⟨_,_,_,em,lm,rw,rfl,rk,gr⟩)
    intro a aw low
    apply prev a aw _ (lm.2 _ aw).2
    rwa [map_at lm lj] at low
  exact h _ iw _ (lm.2 _ iw).2 (succ_here V _)
end IU13B1.RankClock.Rule5.Scope.Minus
