import IU13BNativeRule5TuplePull

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/- Port of UpperRankCollapseElementary at e6547f07c0a1db313632dc46dc61242e8cc46272.
The isolated Rule 5 layer uses push_map for internal composition
and ZFCModel.map_ext for extensional equality. -/
variable {M : ZFCModel.{0}} {n X U Y S T W c p : M.obj}

/-- Copy any original closed comparison algebra through the actual
assignment bijection on the target side of the comparison. The copied
algebra is an internal relation and is literally closed under all four
of the original operations, including existential variation. -/
theorem transport_closed_target
    (im : AssignmentIso M n S T c p) (cx : codes M n X W)
    (cs : codes M n U S) (ct : codes M n Y T) (ci : M.InjOn c U)
    (iso : ∀ x y, M.mem x U → M.mem y U →
      (M.mem (M.app c x) (M.app c y) ↔ M.mem x y))
    {K : M.obj} (closed : Closed M n X U W S K) :
    ∃ J, Closed M n X Y W T J ∧
      ∀ D E, M.atPair J D E ↔
        M.sub D W ∧ M.sub E T ∧ ∃ B, M.atPair K D B ∧ TuplePull M S p B E := by
  obtain ⟨J,r⟩ := M.relate (M.power W) (M.power T) (push p (push S (M.env K)))
    (fun s => ∃ B, M.atPair (s 4) (s 0) B ∧ TuplePull M (s 3) (s 2) B (s 1))
    (by unfold TuplePull; sets16410)
  change M.Rel (M.power W) (M.power T) J
    (fun D E => ∃ B, M.atPair K D B ∧ TuplePull M S p B E) at r
  have read (D E : M.obj) :
      M.atPair J D E ↔ M.sub D W ∧ M.sub E T ∧ ∃ B, M.atPair K D B ∧ TuplePull M S p B E := by
    constructor
    · intro e
      obtain ⟨d,b,hd,hb,eq⟩ := r.1 _ e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact ⟨(M.laws.power_spec _ _).mp hd,(M.laws.power_spec _ _).mp hb,
        (r.2 _ _ hd hb).mp e⟩
    · rintro ⟨d,e,h⟩
      exact (r.2 _ _ ((M.laws.power_spec _ _).mpr d) ((M.laws.power_spec _ _).mpr e)).mpr h
  refine ⟨J,?_,read⟩
  constructor
  · intro i j hi hj D E atoms
    obtain ⟨B,eb⟩ := actual_tuple_pull im.map E
    have ds : M.sub D W := fun z hz => atoms.elim
      (fun r => (r.1 _ |>.mp hz).1) (fun r => (r.1 _ |>.mp hz).1)
    have es : M.sub E T := fun z hz => atoms.elim
      (fun r => (r.2 _ |>.mp hz).1) (fun r => (r.2 _ |>.mp hz).1)
    have old : (atom M W D i j True ∧ atom M S B i j True) ∨
        (atom M W D i j False ∧ atom M S B i j False) :=
      atoms.elim (fun ⟨a,b⟩ => .inl ⟨a,TuplePull.atom_down im cs ci iso hi hj eb b⟩)
        (fun ⟨a,b⟩ => .inr ⟨a,TuplePull.atom_down im cs ci iso hi hj eb b⟩)
    exact (read _ _).mpr ⟨ds,es,B,closed.atoms _ _ hi hj _ _ old,eb⟩
  · intro D E de P Q pn qn
    obtain ⟨_,_,B,k,pB⟩ := (read _ _).mp de
    obtain ⟨L,l⟩ := actual_tuple_pull im.map Q
    exact (read _ _).mpr ⟨fun z hz => (pn _ |>.mp hz).1,fun z hz => (qn _ |>.mp hz).1,
      L,closed.neg _ _ k _ _ pn (pB.minus_down im.map l qn),l⟩
  · intro D E P Q de pq L R lm rm
    obtain ⟨ds,es,B,b,bp⟩ := (read _ _).mp de
    obtain ⟨_,_,A,a,ap⟩ := (read _ _).mp pq
    obtain ⟨V,v⟩ := actual_tuple_pull im.map R
    exact (read _ _).mpr ⟨fun z hz => ds _ (lm _ |>.mp hz).1,
      fun z hz => es _ (rm _ |>.mp hz).1,V,
      closed.conj _ _ _ _ b a _ _ lm (bp.meet_down im.map ap v rm),v⟩
  · intro i hi D E de P Q pp pq
    obtain ⟨_,es,B,b,bp⟩ := (read _ _).mp de
    obtain ⟨L,l⟩ := actual_tuple_pull im.map Q
    have ps : M.sub P W := fun z hz => by
      obtain ⟨_,_,rel⟩ := (pp _).mp hz
      exact (cx _).mpr rel.1
    have qs : M.sub Q T := fun z hz => by
      obtain ⟨_,_,rel⟩ := (pq _).mp hz
      exact (ct _).mpr rel.1
    exact (read _ _).mpr ⟨ps,qs,L,closed.some _ hi _ _ b _ _ pp
      (bp.project_down im cs ct ci es l pq),l⟩

variable {f : M.obj}

/-- Relabel the target of an actual original elementary embedding by
a genuine internal membership isomorphism. Elementarity is for the
full internally coded closed relation algebra at all model naturals. -/
theorem original_elementary_after_target_iso
    (pre : Elementary M X U f) (cm : M.Map c U Y) (ci : M.InjOn c U) (co : M.Onto c U Y)
    (iso : ∀ x y, M.mem x U → M.mem y U →
      (M.mem (M.app c x) (M.app c y) ↔ M.mem x y)) :
    ∃ g, Elementary M X Y g ∧
      ∀ x, M.mem x X → M.app g x = M.app c (M.app f x) := by
  obtain ⟨g,gm,gRead⟩ := push_map pre.1 cm
  have gi : M.InjOn g X := fun x y hx hy e => pre.2.1 _ _ hx hy
    (ci _ _ (pre.1.2 _ hx).1 (pre.1.2 _ hy).1 ((gRead _ hx).symm.trans (e.trans (gRead _ hy))))
  refine ⟨g,⟨gm,gi,?_⟩,gRead⟩
  intro n hn W T cx ct D E gen s t ss tt paths
  obtain ⟨S,cs⟩ := M.map_space n U
  obtain ⟨p,im⟩ := actual_assignment_iso cs ct cm ci co
  obtain ⟨B,bp⟩ := actual_tuple_pull im.map E
  have oldGen (K : M.obj) (kc : Closed M n X U W S K) : M.atPair K D B := by
    obtain ⟨J,jc,r⟩ := transport_closed_target im cx cs ct ci iso kc
    obtain ⟨_,_,L,kl,lp⟩ := (r _ _).mp (gen _ jc)
    exact (lp.unique bp im.map) ▸ kl
  obtain ⟨u,us,eq⟩ := im.onto _ tt
  have sx := (cx _).mp ss
  have uu := (cs _).mp us
  have oldPaths (i : M.obj) (hi : M.mem i n) : M.app u i = M.app f (M.app s i) := by
    have hx := (sx.2 _ hi).1
    apply ci _ _ (uu.2 _ hi).1 (pre.1.2 _ hx).1
    exact (im.reads _ _ us hi).symm.trans
      ((congrArg (fun p => M.app p i) eq).trans ((paths _ hi).trans (gRead _ hx)))
  exact (pre.2.2 _ hn _ _ cx cs _ _ oldGen _ _ ss us oldPaths).trans
    (eq ▸ (bp.read im.map _ us))
end IU13B1.RankClock.Rule5
