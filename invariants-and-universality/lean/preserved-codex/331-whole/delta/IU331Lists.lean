import IU331Unary

/-! The common earlier union, the one coding parameter, and the actual
second application of §3.1.1. No simultaneous choice of HC names. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : Γ → M.obj} {x y z s t Y f j e i I p q d w n : M.obj}
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def root (M : Model.{u}) (f j e s : M.obj) := read M f (read M j (read M e s))
def pool (M : Model.{u}) (f j e i : M.obj) :=
  cut M (tc M (root M f j e M.empty)) fun z => M.mem (rk M z) i

theorem root_hc (H : Host M Y f) (J : Copy M Y j) (ce : CE321.Copy M e) (hs : Xh M s) :
    HC M (root M f j e s) := H.hc _ (J.maps _ (ceMaps ce hs))

theorem earlier (k : First M f j e i) (hs : Xh M s) (z : M.obj) :
    M.mem z (pool M f j e i) ↔ ∃ l, M.mem l i ∧ M.mem z (see M f j e l s) := by
  rw [pool,mem_cut _ ((vRk (V.root M)).mem (.const _))]
  constructor
  · rintro ⟨hz,hi⟩
    refine ⟨_,hi,?_⟩
    rw [k.2.2 _ hi s M.empty hs (empty_Xh M)]
    exact (mem_layer _ _ _).mpr ⟨hz,rfl⟩
  · rintro ⟨l,hl,hm⟩
    rw [k.2.2 _ hl s M.empty hs (empty_Xh M)] at hm
    obtain ⟨a,rfl⟩ := (mem_layer _ _ _).mp hm
    exact ⟨a,hl⟩

def Enum (M : Model.{u}) (d p : M.obj) :=
  ∃ B, M.sub B M.omega ∧ On M B p ∧ ∀ z, M.mem z d ↔ ∃ k, M.mem k B ∧ read M p k = z

theorem enumerate (H : Host M Y f) (J : Copy M Y j) (ce : CE321.Copy M e) (i : M.obj) :
    ∃ p, Enum M (pool M f j e i) p := by
  let d := pool M f j e i
  obtain ⟨g,_,hg⟩ := (root_hc H J ce (empty_Xh M)).enum
  obtain ⟨B,hB⟩ := sep M.omega (p := fun k => M.mem (read M g k) d) (by fo)
  obtain ⟨p,on,hp⟩ := map_exists B (f := read M g) (by fo)
  refine ⟨p,B,fun _ h => ((hB _).mp h).1,on,fun z => ⟨fun hz => ?_,?_⟩⟩
  · have ht := ((mem_cut (tc M (root M f j e M.empty))
      ((vRk (V.root M)).mem (.const i)) z).mp hz).1
    obtain ⟨k,r⟩ := (hg z).mp ht
    have hk := (hB k.v).mpr ⟨k.ok,r.symm ▸ hz⟩
    exact ⟨_,hk,(hp _ hk).trans r⟩
  · rintro ⟨k,hk,rfl⟩
    rw [hp _ hk]
    exact ((hB k).mp hk).2

def bits (M : Model.{u}) (p x : M.obj) :=
  cut M M.omega fun k => M.mem (read M p k) x
theorem vBits (h : V A a) (k : V A b) :
    V A (fun t => bits M (a t) (b t)) := by unfold bits; obj311
theorem bit (p x l : M.obj) :
    M.mem l (bits M p x) ↔ M.mem l M.omega ∧ M.mem (read M p l) x :=
  mem_cut _ (p := fun k => M.mem (read M p k) x) (by fo) _
theorem real_bits (p x : M.obj) : M.sub (bits M p x) M.omega :=
  fun _ h => ((bit _ _ _).mp h).1

theorem faithful (en : Enum M d p) (u : M.sub x d) (v : M.sub y d)
    (eq : bits M p x = bits M p y) : x = y := by
  obtain ⟨B,b,_,e⟩ := en
  apply M.ext
  intro z
  by_cases hz : M.mem z d
  · obtain ⟨l,hl,rfl⟩ := (e _).mp hz
    have a := bit p x l
    rw [eq,bit] at a
    exact ⟨fun h => (a.mpr ⟨b _ hl,h⟩).2,fun h => (a.mp ⟨b _ hl,h⟩).2⟩
  exact iff_of_false (fun h => hz (u _ h)) (fun h => hz (v _ h))

structure Stage (M : Model.{u}) (Y f j e i p : M.obj) : Prop where
  host : Host M Y f
  copy : Copy M Y j
  thin : CE321.Copy M e
  first : First M f j e i
  fixed : Enum M (pool M f j e i) p

theorem Stage.sub (K : Stage M Y f j e i p) (hs : Xh M s) (hx : M.mem x (see M f j e i s)) :
    M.sub x (pool M f j e i) := by
  have a := (root_hc K.host K.copy K.thin hs).hull
  obtain ⟨ht,b⟩ := (mem_layer _ _ _).mp hx
  intro y hy
  exact (earlier K.first hs y).mpr ⟨_,b ▸ (rank_exists a.2.1 ht).lt hy,
    (mem_layer _ _ _).mpr ⟨a.2.1 _ ht _ hy,rfl⟩⟩

def labels (M : Model.{u}) (f j e i p s : M.obj) :=
  CE321.img M (see M f j e i s) (bits M p)
theorem vLabels (f j e i p : M.obj) (h : V A a) :
    V A (fun t => labels M f j e i p (a t)) := by
  unfold labels see
  repeat' first | with_reducible apply CE321.dimg | with_reducible apply vBits |
    with_reducible apply vLayer | step311

theorem label (f j e i p s w : M.obj) :
    M.mem w (labels M f j e i p s) ↔ ∃ x, M.mem x (see M f j e i s) ∧ w = bits M p x :=
  CE321.mem_img _ (vBits (.const _) (V.root M)) _

theorem Stage.same (K : Stage M Y f j e i p) (hs : Xh M s) (ht : Xh M t)
    (hx : M.mem x (see M f j e i s)) :
    M.mem (bits M p x) (labels M f j e i p t) ↔ M.mem x (see M f j e i t) := by
  rw [label]
  constructor
  · rintro ⟨y,hy,eq⟩
    exact (faithful K.fixed (K.sub hs hx) (K.sub ht hy) eq).symm ▸ hy
  exact fun h => ⟨_,h,rfl⟩

theorem Stage.inj (K : Stage M Y f j e i p) :
    Inj M (labels M f j e i p) := by
  intro s t hs ht eq
  apply K.first.2.1 s t hs ht
  apply M.ext
  intro x
  exact ⟨fun h => (K.same hs ht h).mp (eq ▸ (label _ _ _ _ _ _ _).mpr ⟨x,h,rfl⟩),
    fun h => (K.same ht hs h).mp (eq.symm ▸ (label _ _ _ _ _ _ _).mpr ⟨x,h,rfl⟩)⟩

theorem Stage.list (K : Stage M Y f j e i p) (hs : Xh M s) :
    Xh M (labels M f j e i p s) := by
  obtain ⟨g,_,hg⟩ := (root_hc K.host K.copy K.thin hs).enum
  obtain ⟨L,_,r⟩ := map_exists M.omega (f := fun k =>
    if M.mem (read M g k) (see M f j e i s) then bits M p (read M g k) else CE321.blank M)
    (by apply V.ite <;> repeat' first | with_reducible apply vBits | step311)
  apply (CE321.Bridge.listed _).mpr
  refine ⟨fun z hz => ?_,L,fun w => ?_⟩
  · obtain ⟨x,_,rfl⟩ := (label _ _ _ _ _ _ _).mp hz
    exact (M.power_spec _ _).mpr (real_bits _ _)
  rw [label]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := (hg x).mp ((mem_layer _ _ _).mp hx).1
    exact ⟨real_bits _ _,n,by rw [r _ n.ok,hn,ite_eq_left hx]⟩
  · rintro ⟨h,n,rfl⟩
    rw [r _ n.ok] at h ⊢
    split at h
    next k => exact ⟨_,k,ite_eq_left k⟩
    next => exact (CE321.real_blank M h).elim

def singleOp (M : Model.{u}) (f j e i p : M.obj) :=
  tab M (Inputs M (1 : N M).v) fun t => labels M f j e i p (read M t M.empty)
theorem single_spec (f j e i p : M.obj) :
    On M (Inputs M (1 : N M).v) (singleOp M f j e i p) ∧
    ∀ t, Input M (1 : N M).v t →
      read M (singleOp M f j e i p) t = labels M f j e i p (read M t M.empty) := by
  have a := tab_spec (Inputs M (1 : N M).v)
    (vLabels f j e i p ((V.root M).rd (.const M.empty)))
  exact ⟨a.1,fun _ h => a.2 _ ((mem_inputs _ _).mpr h)⟩

theorem z1 (M : Model.{u}) : M.mem M.empty (1 : N M).v := next (0 : N M)
theorem Stage.family (K : Stage M Y f j e i p) :
    Family M (1 : N M).v (unary M (1 : N M).v) (unary M (singleOp M f j e i p)) (Xh M) := by
  refine ⟨ordinal_succ (empty_is_ordinal M),(unary_spec _).1,(unary_spec _).1,?_⟩
  intro k hk
  rw [(unary_spec _).2 _ hk,(unary_spec _).2 _ hk]
  refine ⟨(1 : N M).ok,(single_spec _ _ _ _ _).1,?_⟩
  intro t ht
  rw [(single_spec _ _ _ _ _).2 _ ht]
  exact K.list (ht.2.2 M.empty (z1 _)).1

def emitted (M : Model.{u}) (op q s w : M.obj) :=
  Emits M (unary M op) q (1 : N M).v (unary M M.empty) (1 : N M).v s w

theorem emitted_iff (f j e i p q : M.obj) (hs : X M (read M q s)) (w : M.obj) :
    emitted M (singleOp M f j e i p) q s w ↔ M.mem w (labels M f j e i p (read M q s)) := by
  unfold emitted Emits
  have r (a) (ha : M.mem a (1 : N M).v) :
      read M (read M (unary M (singleOp M f j e i p)) (read M (unary M M.empty) a))
        (unary M (read M q s)) = labels M f j e i p (read M q s) := by
    rw [(unary_spec _).2 _ ha,(unary_spec _).2 _ (z1 M),
      (single_spec _ _ _ _ _).2 _ (one_input hs),(unary_spec _).2 _ (z1 M)]
  exact ⟨fun h => by rw [← r _ (z1 M)]; exact (h _ (z1 M)).mp (z1 M),
    fun h a ha => by rw [r _ ha]; exact iff_of_true ha h⟩

def part (M : Model.{u}) (op q F w : M.obj) :=
  Block M (1 : N M).v (unary M (1 : N M).v) (unary M op) q (1 : N M).v
    (unary M M.empty) (1 : N M).v F w
structure Free (M : Model.{u}) (f j e i p q : M.obj) : Prop where
  columns : ∀ F w, part M (singleOp M f j e i p) q F w → ∀ s, Xh M s →
    (M.mem w (labels M f j e i p (read M q s)) ↔ M.sub F s)
  covers : ∀ s, Xh M s → ∀ w, M.mem w (labels M f j e i p (read M q s)) →
    ∃ F, Small M F ∧ M.sub F s ∧ part M (singleOp M f j e i p) q F w
  rich : ∀ F, Small M F → M.sub F (Cantor M) →
    ∃ B, X M B ∧ ∀ w, M.mem w B ↔ part M (singleOp M f j e i p) q F w

theorem Stage.second (K : Stage M Y f j e i p) (ad : AD M) {J len O : M.obj}
    (ord : Family M J len O M.Ordinal) :
    ∃ q l, IU311Internal.Copy M q l ∧ OrdinalAnswers M J len O q ∧ Free M f j e i p q := by
  obtain ⟨q,l,hq,ans,_,_,sec⟩ := printed_canonical_3_1_1 M ad _ _ _ _ _ _ K.family ord
  have cell : Cell M (1 : N M).v (unary M (1 : N M).v) (1 : N M).v
      (unary M M.empty) (1 : N M).v := by
    refine ⟨⟨(1 : N M).ok,(unary_spec _).1,fun x hx => ?_⟩,CE321.subrefl _,CE321.one_ne M⟩
    rw [(unary_spec _).2 _ hx]
    exact ⟨z1 M,(unary_spec _).2 _ (z1 M)⟩
  obtain ⟨occ,unq,rich,_⟩ := sec _ _ _ cell
  let op := singleOp M f j e i p
  have hs (s) (a : Xh M s) := hq.2.2.1 s a
  have use (s) (a : Xh M s) (w) :
      M.mem w (labels M f j e i p (read M q s)) ↔
        ∃ F, Small M F ∧ M.sub F s ∧ part M op q F w :=
    (emitted_iff _ _ _ _ _ _ (hs s a) _).symm.trans (occ s a w)
  have varies : Varies M (unary M op) q (1 : N M).v (unary M M.empty) (1 : N M).v := by
    apply byContradiction
    intro h
    obtain ⟨a,b,_,ha,hb,_,_,_,ab,_⟩ := fork M
    have inc (s t) (u : Xh M s) (v : Xh M t) : M.sub (labels M f j e i p (read M q s))
        (labels M f j e i p (read M q t)) := fun w hw =>
      (emitted_iff _ _ _ _ _ _ (hs t v) w).mp (byContradiction fun no =>
        h ⟨s,t,w,u,v,(emitted_iff _ _ _ _ _ _ (hs s u) w).mpr hw,no⟩)
    have eq := K.inj _ _ (hs _ ha).1 (hs _ hb).1 (CE321.subeq (inc _ _ ha hb) (inc _ _ hb ha))
    have aeq := hq.2.1 _ _ ((mem_setsH _ _).mpr ha) ((mem_setsH _ _).mpr hb) eq
    exact ab (aeq ▸ CE321.subrefl _)
  refine ⟨q,l,hq,ans,?_⟩
  refine ⟨?_,fun s h w => (use _ h w).mp,rich varies⟩
  intro F w b s h
  rw [use _ h]
  constructor
  · rintro ⟨G,_,g,c⟩
    exact (unq _ _ _ c b) ▸ g
  · intro u
    obtain ⟨t,ht,a⟩ := b.2
    obtain ⟨G,sm,_,c⟩ := (occ t ht w).mp a
    exact ⟨F,(unq _ _ _ c b) ▸ sm,u,b⟩
end IU331
