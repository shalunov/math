import IU331Lists

/-! Fixed finite HC colors. The columns range over actual nodes of M;
no coding parameter or copy occurs in the reader. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c d : Γ → M.obj} {x y z s t Y f j e i I p q w n r u v B : M.obj}
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

def Meets (M : Model.{u}) (n B : M.obj) :=
  M.mem M.empty B ∧ M.mem n B ∧ ∀ x y, M.mem x B → M.mem y B → M.mem (CE321.cap M x y) B
def Allowed (M : Model.{u}) (n B : M.obj) :=
  M.sub B (M.power n) ∧ Meets M n B ∧
    ∀ a b, M.mem a n → M.mem b n → (∀ x, M.mem x B → (M.mem a x ↔ M.mem b x)) → a = b
def Contains (M : Model.{u}) (n u B : M.obj) :=
  Meets M n B ∧ ∀ w, M.mem (CE321.col M n u w) B
def closure (M : Model.{u}) (n u : M.obj) :=
  cut M (M.power n) fun x => ∀ B, Contains M n u B → M.mem x B

theorem dMeets (h : V A a) (k : V A b) : D A (fun t => Meets M (a t) (b t)) := by
  unfold Meets; repeat' first | with_reducible apply CE321.dcap | step311
theorem dAllowed (h : V A a) (k : V A b) : D A (fun t => Allowed M (a t) (b t)) := by
  unfold Allowed; repeat' first | with_reducible apply dMeets | step311
theorem dContains (h : V A a) (k : V A b) (l : V A c) :
    D A (fun t => Contains M (a t) (b t) (c t)) := by
  unfold Contains
  repeat' first | with_reducible apply CE321.dcol | with_reducible apply dMeets | step311
theorem vClosure (h : V A a) (k : V A b) : V A (fun t => closure M (a t) (b t)) := by
  unfold closure; repeat' first | with_reducible apply dContains | step311

theorem closed (n u x : M.obj) : M.mem x (closure M n u) ↔
    M.sub x n ∧ ∀ B, Contains M n u B → M.mem x B := by
  rw [closure,mem_cut _ (by repeat' first | with_reducible apply dContains | step311),M.power_spec]

theorem inside (n u : M.obj) : Contains M n u (closure M n u) := by
  refine ⟨⟨(closed _ _ _).mpr ⟨CE321.emsub _,fun _ h => h.1.1⟩,
    (closed _ _ _).mpr ⟨CE321.subrefl _,fun _ h => h.1.2.1⟩,?_⟩,
    fun w => (closed _ _ _).mpr ⟨CE321.col_sub _ _ _,fun _ h => h.2 w⟩⟩
  intro x y hx hy
  obtain ⟨s,k⟩ := (closed _ _ _).mp hx
  obtain ⟨_,l⟩ := (closed _ _ _).mp hy
  exact (closed _ _ _).mpr ⟨CE321.subtrans (CE321.cap_sub x y) s,
    fun B h => h.1.2.2 _ _ (k B h) (l B h)⟩

theorem closure_good (h : Injects M n u) : Allowed M n (closure M n u) := by
  refine ⟨fun _ hx => (M.power_spec _ _).mpr ((closed _ _ _).mp hx).1,
    (inside n u).1,fun a b ha hb eq => h a b ha hb ?_⟩
  apply M.ext
  intro z
  have k := eq _ ((inside n u).2 z)
  rw [CE321.mem_col,CE321.mem_col] at k
  exact ⟨fun x => (k.mp ⟨ha,x⟩).2,fun x => (k.mpr ⟨hb,x⟩).2⟩

theorem power_good (n : M.obj) : Allowed M n (M.power n) := by
  refine ⟨CE321.subrefl _,⟨(M.power_spec _ _).mpr (CE321.emsub _),
    (M.power_spec _ _).mpr (CE321.subrefl _),fun x y h _ =>
      (M.power_spec _ _).mpr (CE321.subtrans (CE321.cap_sub _ _) ((M.power_spec _ _).mp h))⟩,?_⟩
  intro a b ha _ eq
  have v : M.sub (M.singleton a) n := fun x h => ((singleton_iff _ _).mp h).symm ▸ ha
  exact ((singleton_iff _ _).mp ((eq _ ((M.power_spec _ _).mpr v)).mp
    ((singleton_iff _ _).mpr rfl))).symm

/-- Realization by CE321's disjoint infinite supplies, with the full
column providing an infinite row at every position. -/
theorem realize (hn : M.mem n M.omega) (h : Allowed M n B) :
    ∃ t, Input M n t ∧ CE321.shape M n t = B := by
  have fin := (CE321.nsmall (M:=M) ⟨n,hn⟩).power.down h.1
  obtain ⟨L,_,e⟩ := fin.cover
  have cov (x) (hx : M.mem x B) : ∃ i : N M, read M L i.v = x := by
    obtain ⟨i,_,r⟩ := e _ hx
    exact ⟨i,r⟩
  have sub (x) (hx : M.mem x B) : M.sub x n := (M.power_spec _ _).mp (h.1 _ hx)
  obtain ⟨t,panel⟩ := CE321.panel (p:=fun x => x) (by intro _ _ _ r; exact r)
    cov sub ⟨n,h.2.1.2.1,rfl⟩
  have hit (x) (hx : M.mem x B) :
      ∃ r, M.sub r M.omega ∧ CE321.col M n t r = x := by
    obtain ⟨i,a⟩ := cov x hx
    exact ⟨_,CE321.single_real (cp i 0),panel.on _ _ ⟨hx,i,0,a,rfl⟩⟩
  refine ⟨t,⟨((CE321.Bridge.vector _ _).mpr panel.full.1).1,?_,
    fun x hx => fromCE (panel.full.1.2 x hx) (panel.full.2 x hx)⟩,?_⟩
  · intro a b ha hb k
    apply h.2.2 _ _ ha hb
    intro x hx
    obtain ⟨r,_,rfl⟩ := hit _ hx
    rw [CE321.mem_col,CE321.mem_col,k]
    exact and_congr_left fun _ => iff_of_true ha hb
  apply CE321.subeq
  · intro x hx
    refine ((CE321.mem_shape _ _ _).mp hx).2 _ ⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2,?_⟩
    intro r _
    by_cases k : ∃ x, CE321.Supply M B L x r
    · obtain ⟨x,a⟩ := k
      rw [panel.on _ _ a]; exact a.1
    rw [panel.off _ k]; exact h.2.1.1
  · intro x hx
    obtain ⟨r,hr,eq⟩ := hit _ hx
    exact eq ▸ (CE321.in_shape n t).2.2.2 r hr

def rows (M : Model.{u}) (f n t i : M.obj) :=
  tab M n fun a => layer M (read M f (read M t a)) i
theorem vRows (g : V A a) (h : V A b) (k : V A c) (l : V A d) :
    V A (fun x => rows M (a x) (b x) (c x) (d x)) := by
  unfold rows; repeat' first | with_reducible apply vTab | with_reducible apply vLayer | step311
theorem row (f t i : M.obj) (h : M.mem x n) :
    read M (rows M f n t i) x = layer M (read M f (read M t x)) i :=
  (tab_spec n (f:=fun a => layer M (read M f (read M t a)) i)
    (by apply vLayer <;> fo)).2 _ h

def Same (M : Model.{u}) (n u : M.obj) :=
  ∀ a b, M.mem a n → M.mem b n → read M u a = read M u b
def Early (M : Model.{u}) (f n t i : M.obj) :=
  M.Ordinal i ∧ ¬ Same M n (rows M f n t i) ∧ ∀ k, M.mem k i → Same M n (rows M f n t k)
def index (M : Model.{u}) (f n t : M.obj) := pick M.empty (Early M f n t)
def paint (M : Model.{u}) (f n t : M.obj) :=
  let i := index M f n t
  if Early M f n t i ∧ Injects M n (rows M f n t i)
  then closure M n (rows M f n t i) else M.power n

theorem dSame (h : V A a) (k : V A b) : D A (fun x => Same M (a x) (b x)) := by
  unfold Same; fo
theorem dEarly (g : V A a) (h : V A b) (k : V A c) (l : V A d) :
    D A (fun x => Early M (a x) (b x) (c x) (d x)) := by
  unfold Early
  repeat' first | with_reducible apply dOrd | with_reducible apply dSame |
    with_reducible apply vRows | step311
theorem vIndex (g : V A a) (h : V A b) (k : V A c) :
    V A (fun x => index M (a x) (b x) (c x)) :=
  V.pick (.const _) (dEarly g.up h.up k.up (.last _))
theorem vPaint (g : V A a) (h : V A b) (k : V A c) :
    V A (fun x => paint M (a x) (b x) (c x)) := by
  unfold paint; dsimp only
  apply V.ite
  · exact (dEarly g h k (vIndex g h k)).and (dInj h (vRows g h k (vIndex g h k)))
  · exact vClosure h (vRows g h k (vIndex g h k))
  · exact vPower h

theorem Early.eq (a : Early M f n t i) : index M f n t = i := by
  apply pick_spec a
  intro k b
  rcases internal_ord_compare b.1 a.1 with eq|l|r
  · exact eq
  · exact (b.2.1 (a.2.2 _ l)).elim
  · exact (a.2.1 (b.2.2 _ r)).elim

theorem chosen (a : Early M f n t i) :
    paint M f n t = if Injects M n (rows M f n t i)
      then closure M n (rows M f n t i) else M.power n := by
  simp only [paint,a.eq,a,true_and]
theorem fallback (h : ¬ ∃ i, Early M f n t i) : paint M f n t = M.power n := by
  exact ite_eq_right fun k => h ⟨_,k.1⟩
theorem unary_color (f t : M.obj) : paint M f (1 : N M).v t = M.power (1 : N M).v := by
  apply fallback
  rintro ⟨i,h⟩
  exact h.2.1 fun a b ha hb => by rw [one_index _ ha,one_index _ hb]
theorem good (f n t : M.obj) : Allowed M n (paint M f n t) := by
  unfold paint; dsimp only
  split
  next h => exact closure_good h.2
  next => exact power_good _

def Tuple (M : Model.{u}) (Y n t : M.obj) :=
  On M n t ∧ Injects M n t ∧ ∀ a, M.mem a n → M.mem (read M t a) Y
theorem dTuple (h : V A a) (k : V A b) (l : V A c) :
    D A (fun x => Tuple M (a x) (b x) (c x)) := by unfold Tuple; obj311

theorem first_difference (H : Host M Y f) (ht : Tuple M Y n t)
    (hx : M.mem x n) (hy : M.mem y n) (ne : x ≠ y) : ∃ i, Early M f n t i := by
  let a := read M f (read M t x)
  let b := read M f (read M t y)
  have ha := H.hc _ (ht.2.2 _ hx)
  have hb := H.hc _ (ht.2.2 _ hy)
  have diff : ∃ i, M.Ordinal i ∧ ¬ Same M n (rows M f n t i) := by
    apply byContradiction
    intro no
    have eq (i) (hi : M.Ordinal i) : layer M a i = layer M b i := by
      have k : Same M n (rows M f n t i) := byContradiction fun h => no ⟨_,hi,h⟩
      have r := k x y hx hy
      rwa [row _ _ _ hx,row _ _ _ hy] at r
    exact ne (ht.2.1 _ _ hx hy (H.inj _ _ (ht.2.2 _ hx) (ht.2.2 _ hy)
      (recover ha hb (eq _ ha.good.ord) (eq _ hb.good.ord))))
  obtain ⟨i,hi,d⟩ := diff
  have u := ordinal_succ hi
  obtain ⟨k,hk,bad,min⟩ := least (p:=fun l => ¬ Same M n (rows M f n t l))
    ((dSame (.const _) (vRows (.const _) (.const _) (.const _) (V.root M))).neg)
    ((in_succ_ordinal M i i).mpr (.inr rfl)) d
  exact ⟨k,mem_is_ordinal u hk,bad,fun v hv => byContradiction (min v hv (u.1 k hk v hv))⟩
end IU331
