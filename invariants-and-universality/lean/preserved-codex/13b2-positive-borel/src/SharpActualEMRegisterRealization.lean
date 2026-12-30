import SharpActualEMRegisterPrelude

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpActualTaggedAssignmentAt (V : ZFCModel.{0})
    (Omega Empty One I Fix U Word Move G : V.obj) : Prop :=
  V.Map G Omega U ∧ ∀ n, V.mem n Omega →
    (∀ i p x, V.mem i I → p = V.ordered Empty i →
      V.atPair Word n p → V.atPair Move i x → V.atPair G n x) ∧
    (∀ x p, V.mem x Fix → p = V.ordered One x →
      V.atPair Word n p → V.atPair G n x)

theorem sharp_actual_tagged_assignment_at_def (V : ZFCModel.{0})
    (om em one i f u w m g : Nat) :
    V.D (fun s => sharpActualTaggedAssignmentAt V (s om) (s em) (s one)
      (s i) (s f) (s u) (s w) (s m) (s g)) := by
  unfold sharpActualTaggedAssignmentAt
  repeat first
    | apply D.graph
    | apply D.orderedEq
    | apply D.atom
    | apply D.atPair
    | apply D.every
    | apply D.both
    | apply D.imp

theorem sharp_actual_tagged_assignment_exact {Key I Fixed U word Move : V.obj}
    (key : sharpTermTaggedWord V Key I Fixed) (wm : V.Map word V.omega Key)
    (mm : V.Map Move I U) (fu : V.sub Fixed U) :
    ∃ G, sharpActualTaggedAssignmentAt V V.omega V.empty (V.succ V.empty) I Fixed U word Move G ∧
      ∀ H, sharpActualTaggedAssignmentAt V V.omega V.empty (V.succ V.empty) I Fixed U word Move H → H = G := by
  obtain ⟨G,gm,moves,fixed⟩ := sharp_actual_term_assignment_exists key wm mm fu
  have mount : sharpActualTaggedAssignmentAt V V.omega V.empty (V.succ V.empty) I Fixed U word Move G := by
    refine ⟨gm,fun n no => ⟨?_,?_⟩⟩
    · intro i p x ii pp wn mx
      subst p
      have e := (moves n i no ii wn).trans (map_at mm mx)
      exact e ▸ (gm.2 n no).2
    · intro x p fx pp wn
      subst p
      exact (fixed n x no fx wn) ▸ (gm.2 n no).2
  refine ⟨G,mount,fun H hm => ?_⟩
  have same (n : V.obj) (no : V.mem n V.omega) : V.app H n = V.app G n := by
    obtain ⟨memKey,wn⟩ := wm.2 n no
    rcases (key _).mp memKey with ⟨i,ii,e⟩|⟨x,xf,e⟩
    · have w' : V.atPair word n (V.ordered V.empty i) := e ▸ wn
      exact (map_at hm.1 ((hm.2 n no).1 i _ _ ii rfl w' (mm.2 i ii).2)).trans (moves n i no ii w').symm
    · have w' : V.atPair word n (V.ordered (V.succ V.empty) x) := e ▸ wn
      exact (map_at hm.1 ((hm.2 n no).2 x _ xf rfl w')).trans (fixed n x no xf w').symm
  apply V.laws.ext
  intro p
  constructor
  · intro ph
    obtain ⟨n,no,rfl⟩ := hm.1.1 p ph
    exact same n no ▸ (gm.2 n no).2
  · intro pg
    obtain ⟨n,no,rfl⟩ := gm.1 p pg
    exact (same n no).symm ▸ (hm.1.2 n no).2

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_actual_ordinal_map_append {i U G x : V.obj}
    (gm : V.Map G i U) (xu : V.mem x U) :
    ∃ H, V.Map H (V.succ i) U ∧
      (∀ k y, V.atPair H k y ↔ V.atPair G k y ∨ k = i ∧ y = x) ∧
      (∀ k, V.mem k i → V.app H k = V.app G k) ∧ V.app H i = x := by
  let H := V.sUnion (V.pair G (V.singleton (V.ordered i x)))
  have hh (p : V.obj) : V.mem p H ↔ V.mem p G ∨ p = V.ordered i x := by
    change V.mem p (V.sUnion (V.pair G (V.singleton (V.ordered i x)))) ↔ _
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨z,zp,pz⟩
      rcases (V.laws.pair_spec _ _ _).mp zp with rfl|rfl
      · exact .inl pz
      · exact .inr (((V.laws.pair_spec _ _ _).mp pz).elim id id)
    · rintro (pg|rfl)
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),pg⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have read (k y : V.obj) : V.atPair H k y ↔ V.atPair G k y ∨ k = i ∧ y = x :=
    (hh _).trans (or_congr Iff.rfl ⟨ordered_inj (M := V),fun ⟨e,f⟩ => by subst k; subst y; rfl⟩)
  obtain ⟨R,rr⟩ := V.relate (V.succ i) U (push G (push i (V.env x)))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨ s 0 = s 3 ∧ s 1 = s 4) (by int16410)
  change V.Rel (V.succ i) U R (fun k y => V.atPair G k y ∨ k = i ∧ y = x) at rr
  have u (k y : V.obj)
      (h : V.atPair G k y ∨ k = i ∧ y = x) :
      V.mem y U ∧ (V.mem k i ∧ y = V.app G k ∨ k = i ∧ y = x) := by
    rcases h with h|⟨e,f⟩
    · obtain ⟨ki,yu⟩ := pair_domain gm h
      exact ⟨yu,.inl ⟨ki,(map_at gm h).symm⟩⟩
    · exact ⟨f.symm ▸ xu,.inr ⟨e,f⟩⟩
  have total (k : V.obj) (ks : V.mem k (V.succ i)) :
      ∃ y, V.mem y U ∧ (V.atPair G k y ∨ k = i ∧ y = x) ∧
      ∀ z, V.mem z U → (V.atPair G k z ∨ k = i ∧ z = x) → z = y := by
    rcases (V.mem_succ _ _).mp ks with ki|rfl
    · exact ⟨_,(gm.2 _ ki).1,.inl (gm.2 _ ki).2,fun z _ hz =>
        (u k z hz).2.elim And.right (fun ⟨e,_⟩ => (IU16410.not_self V _ (e ▸ ki)).elim)⟩
    · exact ⟨x,xu,.inr ⟨rfl,rfl⟩,fun z _ hz =>
        (u k z hz).2.elim (fun ⟨δ,_⟩ => (IU16410.not_self V _ δ).elim) And.right⟩
  obtain ⟨rm,_⟩ := rr.map total
  have he : H = R := by
    apply V.laws.ext
    intro p
    refine ⟨fun hp => ?_,fun hp => ?_⟩
    · rcases (hh p).mp hp with pg|rfl
      · obtain ⟨a,ai,rfl⟩ := gm.1 p pg
        exact (rr.2 _ _ ((V.mem_succ _ _).mpr (.inl ai)) (gm.2 _ ai).1).mpr (.inl pg)
      · exact (rr.2 i x ((V.mem_succ _ _).mpr (.inr rfl)) xu).mpr (.inr ⟨rfl,rfl⟩)
    · obtain ⟨a,b,ai,bu,rfl⟩ := rr.1 p hp
      exact (read a b).mpr ((rr.2 _ _ ai bu).mp hp)
  subst R
  exact ⟨H,rm,read,fun k ki => map_at rm ((read _ _).mpr (.inl (gm.2 _ ki).2)),
    map_at rm ((read _ _).mpr (.inr ⟨rfl,rfl⟩))⟩

/-- In one actual term register block, a new ordinary/skolem operation
uses only earlier register values and named fixed constants. -/
theorem sharp_actual_em_register_step
    {i U G Fix Key Word c D Eval Def : V.obj}
    (gm : V.Map G i U) (du : V.mem Def U)
    (keys : sharpTermTaggedWord V Key i Fix) (fix : V.sub Fix U)
    (wm : V.Map Word V.omega Key) (ev : V.Map Eval D U) :
    ∃ H A x, sharpActualTaggedAssignmentAt V V.omega V.empty (V.succ V.empty) i Fix U Word G A ∧
      ((V.mem (V.ordered c A) D ∧ V.atPair Eval (V.ordered c A) x) ∨
        (¬ V.mem (V.ordered c A) D ∧ x = Def)) ∧
      V.Map H (V.succ i) U ∧
      (∀ k y, V.atPair H k y ↔ V.atPair G k y ∨ k = i ∧ y = x) ∧
      (∀ k, V.mem k i → V.app H k = V.app G k) ∧ V.app H i = x := by
  obtain ⟨A,ar,_⟩ := sharp_actual_tagged_assignment_exact keys wm gm fix
  let j := V.ordered c A
  have xexists : ∃ x, V.mem x U ∧ ((V.mem j D ∧ V.atPair Eval j x) ∨ (¬ V.mem j D ∧ x = Def)) := by
    by_cases jd : V.mem j D
    · exact ⟨_,(ev.2 _ jd).1,.inl ⟨jd,(ev.2 _ jd).2⟩⟩
    · exact ⟨Def,du,.inr ⟨jd,rfl⟩⟩
  obtain ⟨x,xu,xr⟩ := xexists
  obtain ⟨H,hm,hr,keep,hx⟩ := sharp_actual_ordinal_map_append gm xu
  exact ⟨H,A,x,ar,xr,hm,hr,keep,hx⟩

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 1600
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpActualRegisterStepAt (V : ZFCModel.{0})
    (Omega Empty One N U Fix Codes Words Dom Eval Default G H : V.obj) : Prop :=
  ∃ i c w A x z j p, V.mem i N ∧ V.Map G i U ∧
    V.atPair Codes i c ∧ V.atPair Words i w ∧
    sharpActualTaggedAssignmentAt V Omega Empty One i Fix U w G A ∧
    j = V.ordered c A ∧
    ((V.mem j Dom ∧ V.atPair Eval j x) ∨ (¬ V.mem j Dom ∧ x = Default)) ∧
    z = V.succ i ∧ V.Map H z U ∧ p = V.ordered i x ∧
    ∀ q, V.mem q H ↔ V.mem q G ∨ q = p

theorem sharp_actual_register_step_at_def (V : ZFCModel.{0})
    (om em one n u fix c w d e defa g h : Nat) :
    V.D (fun s => sharpActualRegisterStepAt V (s om) (s em) (s one) (s n) (s u) (s fix)
      (s c) (s w) (s d) (s e) (s defa) (s g) (s h)) := by
  unfold sharpActualRegisterStepAt
  repeat first
    | apply sharp_actual_tagged_assignment_at_def
    | apply D.graph
    | apply D.succEq
    | apply D.orderedEq
    | apply D.equal
    | apply D.atom
    | apply D.atPair
    | apply D.some
    | apply D.every
    | apply D.both
    | apply D.either
    | apply D.iff
    | apply D.neg

private theorem equal_map_domain {G i j U : V.obj} (gm : V.Map G i U) (gn : V.Map G j U) : i = j :=
  V.laws.ext _ _ fun k => ⟨fun ki => (pair_domain gn (gm.2 k ki).2).1,
    fun kj => (pair_domain gm (gn.2 k kj).2).1⟩

theorem sharp_actual_register_step_unique {N U Fix Codes Words CodeStock WordStock Dom Eval Default G H J : V.obj}
    (codes : V.Map Codes N CodeStock) (words : V.Map Words N WordStock) (fix : V.sub Fix U)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (eval : V.Map Eval Dom U)
    (h : sharpActualRegisterStepAt V V.omega V.empty (V.succ V.empty) N U Fix Codes Words Dom Eval Default G H)
    (k : sharpActualRegisterStepAt V V.omega V.empty (V.succ V.empty) N U Fix Codes Words Dom Eval Default G J) :
    H = J := by
  obtain ⟨i,c,w,A,x,z,j,p,inN,gm,ic,iw,ar,ej,rx,_,_,ep,rh⟩ := h
  obtain ⟨i',c',w',A',x',z',j',p',iN',gm',ic',iw',ar',ej',rx',_,_,ep',rk⟩ := k
  have ei := equal_map_domain gm gm'
  subst i'
  have ec : c = c' := (map_at codes ic).symm.trans (map_at codes ic')
  have ew : w = w' := (map_at words iw).symm.trans (map_at words iw')
  subst c' w'
  obtain ⟨K,key,wk⟩ := legal i inN
  have emap : V.Map w V.omega K := (map_at words iw) ▸ wk
  obtain ⟨B,_,uniq⟩ := sharp_actual_tagged_assignment_exact key emap gm fix
  have ea := (uniq A ar).trans (uniq A' ar').symm
  subst A'
  subst j
  subst j'
  have ex : x = x' := by
    rcases rx with ⟨_,hx⟩|⟨no,ex⟩ <;> rcases rx' with ⟨mem,hy⟩|⟨ny,ey⟩
    · exact (map_at eval hx).symm.trans (map_at eval hy)
    · exact (ny (pair_domain eval hx).1).elim
    · exact (no mem).elim
    · exact ex.trans ey.symm
  subst x'
  subst p
  subst p'
  exact V.laws.ext _ _ fun x => (rh x).trans (rk x).symm

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_actual_register_step_exists
    {N i U Fix Codes Words CodeStock WordStock Dom Eval Default G : V.obj}
    (ini : V.mem i N) (gm : V.Map G i U)
    (codes : V.Map Codes N CodeStock) (words : V.Map Words N WordStock) (fix : V.sub Fix U)
    (legal : ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (eval : V.Map Eval Dom U) (du : V.mem Default U) :
    ∃ H, sharpActualRegisterStepAt V V.omega V.empty (V.succ V.empty) N U Fix Codes Words Dom Eval Default G H ∧
      V.Map H (V.succ i) U ∧ ∀ z, V.mem z G → V.mem z H := by
  obtain ⟨K,keys,wm⟩ := legal
  obtain ⟨H,A,x,assign,found,hm,rows,_,_⟩ := sharp_actual_em_register_step gm du keys fix wm eval
    (c := V.app Codes i)
  have keep (z : V.obj) (zg : V.mem z G) : V.mem z H := by
    obtain ⟨k,_,rfl⟩ := gm.1 z zg
    exact (rows _ _).mpr (.inl zg)
  refine ⟨H,⟨i,_,_,A,x,V.succ i,V.ordered (V.app Codes i) A,V.ordered i x,ini,gm,
    (codes.2 _ ini).2,(words.2 _ ini).2,assign,rfl,found,rfl,hm,rfl,?_⟩,hm,keep⟩
  intro p
  constructor
  · intro hp
    obtain ⟨k,_,rfl⟩ := hm.1 p hp
    exact ((rows _ _).mp hp).elim Or.inl (fun ⟨e,f⟩ => .inr (by rw [f,e]))
  · rintro (pg|rfl)
    · exact keep _ pg
    · exact (rows _ _).mpr (.inr ⟨rfl,rfl⟩)

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 1800
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpActualRegisterParameters (V : ZFCModel.{0}) (N U Fix Codes Words Dom Eval Default : V.obj) : V.obj :=
  V.ordered V.omega (V.ordered V.empty (V.ordered (V.succ V.empty) (V.ordered N (V.ordered U (V.ordered Fix (V.ordered Codes (V.ordered Words (V.ordered Dom (V.ordered Eval Default)))))))))

def sharpActualPackedRegisterStep (V : ZFCModel.{0}) (p G H : V.obj) : Prop :=
  ∃ Omega Empty One N U Fix Codes Words Dom Eval Default t1 t2 t3 t4 t5 t6 t7 t8 t9,
    p = V.ordered Omega t1 ∧
    t1 = V.ordered Empty t2 ∧
    t2 = V.ordered One t3 ∧
    t3 = V.ordered N t4 ∧
    t4 = V.ordered U t5 ∧
    t5 = V.ordered Fix t6 ∧
    t6 = V.ordered Codes t7 ∧
    t7 = V.ordered Words t8 ∧
    t8 = V.ordered Dom t9 ∧
    t9 = V.ordered Eval Default ∧
    sharpActualRegisterStepAt V Omega Empty One N U Fix Codes Words Dom Eval Default G H

theorem sharp_actual_packed_register_step_def (V : ZFCModel.{0}) (p g h : Nat) :
    V.D (fun s => sharpActualPackedRegisterStep V (s p) (s g) (s h)) := by
  unfold sharpActualPackedRegisterStep
  repeat first
    | apply sharp_actual_register_step_at_def
    | apply D.orderedEq
    | apply D.some
    | apply D.both

theorem sharp_actual_packed_register_step_exact (V : ZFCModel.{0})
    (N U Fix Codes Words Dom Eval Default G H : V.obj) :
    sharpActualPackedRegisterStep V (sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default) G H ↔
      sharpActualRegisterStepAt V V.omega V.empty (V.succ V.empty) N U Fix Codes Words Dom Eval Default G H := by
  constructor
  · rintro ⟨Omega,Empty,One,N,U,Fix,Codes,Words,Dom,Eval,Default,t1,t2,t3,t4,t5,t6,t7,t8,t9,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hp⟩
    unfold sharpActualRegisterParameters at h0
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) h0
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h1)
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h2)
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h3)
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h4)
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h5)
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h6)
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h7)
    obtain ⟨rfl,es⟩ := ordered_inj (M := V) (es.trans h8)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (es.trans h9)
    exact hp
  · intro h
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

def sharpActualTotalRegisterStep (V : ZFCModel.{0}) (p G H : V.obj) : Prop :=
  sharpActualPackedRegisterStep V p G H ∨ (¬ ∃ X, sharpActualPackedRegisterStep V p G X) ∧ H = G

theorem sharp_actual_total_register_step_def (V : ZFCModel.{0}) (p g h : Nat) :
    V.D (fun s => sharpActualTotalRegisterStep V (s p) (s g) (s h)) := by
  unfold sharpActualTotalRegisterStep
  repeat first
    | apply sharp_actual_packed_register_step_def
    | apply D.equal
    | apply D.some
    | apply D.both
    | apply D.either
    | apply D.neg

theorem sharp_actual_register_history
    {N U Fix Codes Words CodeStock WordStock Dom Eval Default : V.obj}
    (on : V.Ordinal N) (codes : V.Map Codes N CodeStock) (words : V.Map Words N WordStock)
    (fix : V.sub Fix U)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (eval : V.Map Eval Dom U) :
    ∃ F, relativeHistory V (sharpActualTotalRegisterStep V
      (sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default)) N F := by
  let p := sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default
  have ex := sharp_actual_packed_register_step_exact V N U Fix Codes Words Dom Eval Default
  have uniq (G H J : V.obj) (h : sharpActualTotalRegisterStep V p G H)
        (j : sharpActualTotalRegisterStep V p G J) : H = J := by
    rcases h with h|⟨nh,eh⟩ <;> rcases j with j|⟨nj,ej⟩
    · exact sharp_actual_register_step_unique codes words fix legal eval ((ex _ _).mp h) ((ex _ _).mp j)
    · exact (nj ⟨H,h⟩).elim
    · exact (nh ⟨J,j⟩).elim
    · exact eh.trans ej.symm
  have total (G : V.obj) : ∃ H, sharpActualTotalRegisterStep V p G H := by
    by_cases h : ∃ H, sharpActualPackedRegisterStep V p G H
    · obtain ⟨H,h⟩ := h
      exact ⟨H,.inl h⟩
    · exact ⟨G,.inr ⟨h,rfl⟩⟩
  exact relative_history_with_parameter p (sharp_actual_total_register_step_def V) uniq total on

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 1800
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpGoodRegisterStage (V : ZFCModel.{0}) (F U i : V.obj) : Prop :=
  ∀ G, V.atPair F i G → V.Map G i U ∧
    ∀ j H, V.mem j i → V.atPair F j H → V.sub H G

theorem sharp_good_register_stage_def (V : ZFCModel.{0}) (f u i : Nat) :
    V.D (fun s => sharpGoodRegisterStage V (s f) (s u) (s i)) := by
  unfold sharpGoodRegisterStage Sets.sub
  repeat first
    | apply D.graph
    | apply D.atom
    | apply D.atPair
    | apply D.every
    | apply D.both
    | apply D.imp

private theorem strict_succ_before_limit {i j : V.obj} (oi : V.Ordinal i) (ji : V.mem j i)
    (lim : ¬ ∃ k, V.mem k i ∧ i = V.succ k) : V.mem (V.succ j) i := by
  rcases sharp_em_register_trichotomy (sharp_em_succ_ordinal (ord_mem oi ji)) oi with eq|lt|gt
  · exact (lim ⟨j,ji,eq.symm⟩).elim
  · exact lt
  · rcases (V.mem_succ _ _).mp gt with lt|rfl
    · exact (IU16410.not_self V _ (oi.1 _ ji _ lt)).elim
    · exact (IU16410.not_self V _ ji).elim

theorem sharp_actual_register_history_good
    {N U Fix Codes Words CodeStock WordStock Dom Eval Default F : V.obj}
    (on : V.Ordinal N) (codes : V.Map Codes N CodeStock) (words : V.Map Words N WordStock)
    (fix : V.sub Fix U)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (eval : V.Map Eval Dom U) (du : V.mem Default U)
    (fh : relativeHistory V (sharpActualTotalRegisterStep V
      (sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default)) N F) :
    ∀ i, V.mem i (V.succ N) → sharpGoodRegisterStage V F U i := by
  obtain ⟨_,W,rfl,fm,rule⟩ := fh
  have os := sharp_em_succ_ordinal on
  let p := sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default
  have spec := sharp_actual_packed_register_step_exact V N U Fix Codes Words Dom Eval Default
  obtain ⟨B,br⟩ := V.cut (V.succ N) (push F (V.env U))
    (fun s => ¬ sharpGoodRegisterStage V (s 1) (s 2) (s 0)) ((sharp_good_register_stage_def V 1 2 0).neg)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ N) ∧ ¬ sharpGoodRegisterStage V F U i at br
  intro i ii
  apply Classical.byContradiction
  intro hp
  obtain ⟨n,nb,min⟩ := V.laws.foundation B (nonempty_set ((br i).mpr ⟨ii,hp⟩))
  obtain ⟨nn,fail⟩ := (br _).mp nb
  have nor := ord_mem os nn
  have past (j : V.obj) (jn : V.mem j n) : sharpGoodRegisterStage V F U j :=
    Classical.byContradiction (fun no => min _ jn ((br _).mpr ⟨os.1 _ nn _ jn,no⟩))
  let v (j : V.obj) := V.app F j
  have value (j : V.obj) (jn : V.mem j n) : V.atPair F j (v j) := (fm.2 _ (os.1 _ nn _ jn)).2
  have mf (j : V.obj) (jn : V.mem j n) : V.Map (v j) j U := (past j jn _ (value j jn)).1
  have inc (i j : V.obj) (in' : V.mem i n) (jn : V.mem j n) (ij : V.mem i j) : V.sub (v i) (v j) :=
    (past j jn _ (value j jn)).2 _ _ ij (value i in')
  apply fail
  intro G fg
  have step := rule _ _ fg
  by_cases sn : ∃ b, V.mem b n ∧ n = V.succ b
  · obtain ⟨b,bn,eb⟩ := sn
    have bN : V.mem b N := by
      rcases (V.mem_succ _ _).mp nn with nN|e
      · exact on.1 _ nN _ bn
      · exact e ▸ bn
    have got := step.1 b (v b) bn eb (value b bn)
    obtain ⟨X,hx,xm,keeps⟩ := sharp_actual_register_step_exists bN (mf b bn)
      codes words fix (legal _ bN) eval du
    have eq : G = X := by
      rcases got with got|⟨no,_⟩
      · exact sharp_actual_register_step_unique codes words fix legal eval ((spec _ _).mp got) hx
      · exact (no ⟨X,(spec _ _).mpr hx⟩).elim
    subst X
    refine ⟨eb.symm ▸ xm,?_⟩
    intro j H jn fj p hp
    rcases (V.mem_succ _ _).mp (eb ▸ jn) with jb|rfl
    · have hsub := (past b bn _ (value b bn)).2 j H jb fj
      exact keeps _ (hsub _ hp)
    · have hv := map_at fm fj
      exact keeps _ (by simpa only [v,hv] using hp)
  · have unionRead (q : V.obj) : V.mem q G ↔ ∃ j, V.mem j n ∧ V.mem q (v j) :=
      (step.2 sn q).trans ⟨fun ⟨j,H,jn,jh,qh⟩ => ⟨j,jn,by simpa only [v,map_at fm jh] using qh⟩,
        fun ⟨j,jn,qj⟩ => ⟨j,_,jn,value j jn,qj⟩⟩
    have typed (q : V.obj) (qg : V.mem q G) : ∃ k y, V.mem k n ∧ V.mem y U ∧ q = V.ordered k y := by
      obtain ⟨j,jn,qj⟩ := (unionRead q).mp qg
      obtain ⟨k,kj,e⟩ := (mf j jn).1 q qj
      exact ⟨k,_,nor.1 _ jn _ kj,((mf j jn).2 _ kj).1,e⟩
    have existsPair (k : V.obj) (kn : V.mem k n) : ∃ y, V.mem y U ∧ V.atPair G k y := by
      have jn := strict_succ_before_limit nor kn sn
      obtain ⟨yu,ky⟩ := (mf _ jn).2 k ((V.mem_succ _ _).mpr (.inr rfl))
      exact ⟨_,yu,(unionRead _).mpr ⟨_,jn,ky⟩⟩
    have uniqPair (k y z : V.obj) (gy : V.atPair G k y) (gz : V.atPair G k z) : y = z := by
      obtain ⟨i,in',yi⟩ := (unionRead _).mp gy
      obtain ⟨j,jn,zj⟩ := (unionRead _).mp gz
      have same (k' : V.obj) (k'n : V.mem k' n) (ky : V.atPair (v k') k y)
          (kz : V.atPair (v k') k z) := (map_at (mf _ k'n) ky).symm.trans (map_at (mf _ k'n) kz)
      rcases nor.2.2 _ _ in' jn with e|lt|gt
      · exact same i in' yi (e.symm ▸ zj)
      · exact same j jn (inc i j in' jn lt _ yi) zj
      · exact same i in' yi (inc j i jn in' gt _ zj)
    obtain ⟨R,r⟩ := V.relate n U (V.env G)
      (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    change V.Rel n U R (V.atPair G) at r
    obtain ⟨rm,_⟩ := r.map (fun k kn => by
      obtain ⟨y,yu,ky⟩ := existsPair k kn
      exact ⟨y,yu,ky,fun z _ kz => uniqPair k z y kz ky⟩)
    have eq : R = G := by
      apply V.laws.ext
      intro q
      refine ⟨fun qr => ?_,fun qg => ?_⟩
      · obtain ⟨k,y,kn,yu,rfl⟩ := r.1 q qr
        exact (r.2 k y kn yu).mp qr
      · obtain ⟨k,y,kn,yu,rfl⟩ := typed q qg
        exact (r.2 k y kn yu).mpr qg
    exact ⟨eq ▸ rm,fun j H jn jH z hz => (unionRead z).mpr ⟨j,jn,by simpa only [v,map_at fm jH] using hz⟩⟩

/-- An actual term tape has one final set-coded evaluation, and each
register is the genuine selector row on the actual prior assignments. -/
theorem sharp_actual_register_evaluation
    {N U Fix Codes Words CodeStock WordStock Dom Eval Default : V.obj}
    (on : V.Ordinal N) (codes : V.Map Codes N CodeStock) (words : V.Map Words N WordStock)
    (fix : V.sub Fix U)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (eval : V.Map Eval Dom U) (du : V.mem Default U) :
    ∃ F Result, relativeHistory V (sharpActualTotalRegisterStep V
      (sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default)) N F ∧
      V.atPair F N Result ∧ V.Map Result N U ∧
      ∀ i, V.mem i N → ∃ G H A x,
        V.atPair F i G ∧ V.atPair F (V.succ i) H ∧
        sharpActualTaggedAssignmentAt V V.omega V.empty (V.succ V.empty) i Fix U (V.app Words i) G A ∧
        ((V.mem (V.ordered (V.app Codes i) A) Dom ∧ V.atPair Eval (V.ordered (V.app Codes i) A) x) ∨
          (¬ V.mem (V.ordered (V.app Codes i) A) Dom ∧ x = Default)) ∧
        V.atPair Result i x := by
  obtain ⟨F,fh⟩ := sharp_actual_register_history on codes words fix legal eval
  have good := sharp_actual_register_history_good on codes words fix legal eval du fh
  have atN : V.mem N (V.succ N) := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨_,W,rfl,fm,rule⟩ := fh
  have Nrow := (fm.2 _ atN).2
  have Nmap := (good _ atN _ Nrow).1
  refine ⟨F,_,⟨_,W,rfl,fm,rule⟩,Nrow,Nmap,?_⟩
  intro i iN
  have ii : V.mem i (V.succ N) := (V.mem_succ _ _).mpr (.inl iN)
  have si : V.mem (V.succ i) (V.succ N) := by
    rcases sharp_em_register_trichotomy (sharp_em_succ_ordinal (ord_mem on iN)) on with eq|lt|gt
    · exact (V.mem_succ _ _).mpr (.inr eq)
    · exact (V.mem_succ _ _).mpr (.inl lt)
    · rcases (V.mem_succ _ _).mp gt with e|rfl
      · exact (IU16410.not_self V _ (on.1 _ iN _ e)).elim
      · exact (IU16410.not_self V _ iN).elim
  let G := V.app F i
  let H := V.app F (V.succ i)
  have gr : V.atPair F i G := (fm.2 _ ii).2
  have hr : V.atPair F (V.succ i) H := (fm.2 _ si).2
  have gm := (good _ ii _ gr).1
  obtain ⟨J,j,_,_⟩ := sharp_actual_register_step_exists iN gm codes words fix (legal i iN) eval du
  have packed := sharp_actual_packed_register_step_exact V N U Fix Codes Words Dom Eval Default
  have step := (rule _ _ hr).1 i G ((V.mem_succ _ _).mpr (.inr rfl)) rfl gr
  have nominal : sharpActualRegisterStepAt V V.omega V.empty (V.succ V.empty) N U Fix Codes Words Dom Eval Default G H := by
    rcases step with h|⟨no,_⟩
    · exact (packed _ _).mp h
    · exact (no ⟨J,(packed _ _).mpr j⟩).elim
  obtain ⟨i',c',w',A',x',z',j',p',iN',gMap,ic,iw,ar,ej,rx,sz,Hm,ep,new⟩ := nominal
  have eqi : i' = i := V.laws.ext _ _ fun k =>
    ⟨fun ki => (pair_domain gm (gMap.2 _ ki).2).1,fun ki => (pair_domain gMap (gm.2 _ ki).2).1⟩
  subst i'
  have ec := map_at codes ic
  have ew := map_at words iw
  subst c' w'
  have hx : V.atPair H i x' := (new _).mpr (.inr ep.symm)
  have endrow : V.atPair (V.app F N) i x' := by
    rcases (V.mem_succ _ _).mp si with less|eq
    · exact (good N atN _ Nrow).2 _ _ less hr _ hx
    · have same := congrArg (V.app F) eq
      exact same ▸ hx
  exact ⟨G,H,A',x',gr,hr,ar,ej ▸ rx,endrow⟩

end IU13B2.Dyadic.InternalTree.Loom
