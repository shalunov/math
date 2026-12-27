import IU891Deletion

/-! The actual matching data and the internal output function on every
source tuple, including on tuples not in any prescribed large set. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


def attachDegree (b : Real M) (d : M.obj) :=
  pick M.empty (fun e => ∃ x : Real M, d = degree x ∧ e = degree (join b x))

theorem attachV {b : Γ → Real M} {d : Γ → M.obj} (h : RV A b) (g : V A d) :
    V A (fun a => attachDegree (b a) (d a)) := by
  apply V.pick (V.const _)
  apply D.exR
  have x := RV.view (V.last A.up)
  exact (g.up.up.eq (V.degree x)).and ((V.last A).up.eq (V.degree (joinV h.up.up x)))

theorem attach_degree (b x : Real M) : attachDegree b (degree x) = degree (join b x) := by
  unfold attachDegree
  apply pick_spec
  · exact ⟨x,rfl,rfl⟩
  rintro _ ⟨y,e,rfl⟩
  obtain ⟨xy,yx⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (yx.trans (join_r _ _)),
    join_le (join_l _ _) (xy.trans (join_r _ _))⟩

theorem attach_translate {a b : Real M} (h : TLe a b) (z : Real M) :
    attachDegree b (degree (join a z)) = degree (join b z) := by
  rw [attach_degree]
  exact (degree_eq _ _).mpr
    ⟨join_le (join_l _ _) (join_le (h.trans (join_l _ _)) (join_r _ _)),
      join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))⟩

theorem attach_mem (b : Real M) (h : M.mem x (degrees M)) :
    M.mem (attachDegree b x) (degrees M) := by
  obtain ⟨y,rfl⟩ := (mem_degrees _).mp h
  rw [attach_degree]
  exact in_degrees _

def Word.rows (W : Word M) (j : N M) := read M W.indices j.v
def Word.par (W : Word M) (j : N M) (t : M.obj) := param M (read M W.params j.v) t
def Word.site (W : Word M) (j : N M) (t : M.obj) :=
  j < W.n ∧ M.mem j.v W.tags ∧ M.mem t (W.rows j)
def Word.cat (W : Word M) (j : N M) := j < W.n ∧ ¬ M.mem j.v W.tags
def Word.outcomes (W : Word M) := tuples W.w W.n
def Word.full (W : Word M) := wordLaw W.w W.n

def entry (R : M.obj) (j : N M) (t : M.obj) := read M R (M.ordered j.v t)
def whichBlock (R : M.obj) (j : N M) (t : M.obj) :=
  asN M (first M (entry R j t))
def whichRow (R : M.obj) (j : N M) (t : M.obj) := second M (entry R j t)
def whichCat (C : M.obj) (j : N M) := asN M (read M C j.v)

/-- R and C are internal tables. Both inequalities concern the original
block order. No same-type order condition is included. -/
structure Matching (W T : Word M) (R C : M.obj) : Prop where
  random : ∀ j t, T.site j t →
    entry R j t = M.ordered (whichBlock R j t).v (whichRow R j t) ∧
    M.atPair R (M.ordered j.v t) (entry R j t) ∧
    W.site (whichBlock R j t) (whichRow R j t) ∧
    TLe (W.par (whichBlock R j t) (whichRow R j t)) (T.par j t)
  distinct : ∀ j t k s, T.site j t → T.site k s →
    entry R j t = entry R k s → j = k ∧ t = s
  category : ∀ j, T.cat j → read M C j.v = (whichCat C j).v ∧
    M.atPair C j.v (whichCat C j).v ∧ W.cat (whichCat C j)
  order : ∀ j t k, T.site j t → T.cat k →
    (j < k → whichBlock R j t < whichCat C k) ∧
    (k < j → whichCat C k < whichBlock R j t)

def OrderedMatching (M : Model.{u}) :=
  AD M → ∀ W T : Word M,
    (∃ F, Realizes M W.outcomes W.full T.outcomes T.full F) ↔
      ∃ R C, Matching W T R C

def newRow (T : Word M) (R p : M.obj) (j : N M) (t : M.obj) :=
  attachDegree (T.par j t) (read M (read M p (whichBlock R j t).v) (whichRow R j t))

theorem newRowV (T : Word M) (R : M.obj) {a b : Γ → M.obj} {c : Γ → N M}
    (g : V A a) (h : Num A c) (d : V A b) :
    V A (fun z => newRow T R (a z) (c z) (b z)) := by
  have e := (V.const R).rd (h.v.ord d)
  exact attachV (RV.view (((V.const T.params).rd h.v).rd d))
    ((g.rd (Num.norm (IU881.firstV e)).v).rd (secondV e))

def newBlock (T : Word M) (R C p : M.obj) (j : N M) :=
  if M.mem j.v T.tags then graphOn M (T.rows j) (newRow T R p j)
  else read M p (whichCat C j).v

theorem newBlockV (T : Word M) (R C : M.obj) {a : Γ → M.obj} {c : Γ → N M}
    (g : V A a) (h : Num A c) :
    V A (fun z => newBlock T R C (a z) (c z)) :=
  V.ite (h.v.mem (V.const _))
    (vgraph ((V.const _).rd h.v) (newRowV T R g.up h.up (V.last _)))
    (g.rd (Num.norm ((V.const C).rd h.v)).v)

def assemble (T : Word M) (R C p : M.obj) :=
  graphOn M T.n.v (fun x => newBlock T R C p (asN M x))

theorem assembleV (T : Word M) (R C : M.obj) {a : Γ → M.obj} (g : V A a) :
    V A (fun z => assemble T R C (a z)) :=
  vgraph (V.const _) (newBlockV _ _ _ g.up (Num.norm (V.last _)))

def forward (W T : Word M) (R C : M.obj) := graphOn M W.outcomes (assemble T R C)

variable {W T : Word M} {R s t : M.obj}

theorem input_degree (hp : At W.w W.n p) (h : W.site j t) :
    M.mem (read M (read M p j.v) t) (degrees M) :=
  slot_mem (W.random j h.1 h.2.1) h.2.2 (hp.2 j h.1)

theorem output_block (a : Matching W T R C) (hp : At W.w W.n p) (l : j < T.n) :
    M.mem (newBlock T R C p j) (space T.w j) := by
  unfold newBlock
  split
  next h =>
    rw [(T.random j l h).domain,mem_vectors]
    apply maps_graph (newRowV T R (V.const p) (Num.const j) (V.root M))
    intro t ht
    exact attach_mem _ (input_degree hp (a.random _ _ ⟨l,h,ht⟩).2.2.1)
  next h =>
    have g := (a.category j ⟨l,h⟩).2.2
    rw [(T.category j l h).domain,← (W.category _ g.1 g.2).domain]
    exact hp.2 _ g.1

theorem assemble_read (T : Word M) (R C p : M.obj) (l : j < T.n) :
    read M (assemble T R C p) j.v = newBlock T R C p j := by
  rw [assemble,rd_graph (newBlockV _ _ _ (V.const _) (Num.norm (V.root M))) l,asN_v]

theorem assemble_at (a : Matching W T R C) (hp : At W.w W.n p) :
    At T.w T.n (assemble T R C p) := by
  refine ⟨maps_graph (newBlockV _ _ _ (V.const _) (Num.norm (V.root M))) ?_,?_⟩
  · intro x hx
    let j : N M := ⟨x,Slots.nat_sub T.n _ hx⟩
    change M.mem (newBlock T R C p (asN M j.v)) T.w.cap
    rw [asN_v]
    exact (T.valid j hx).1 _ (output_block a hp hx)
  · intro j hj
    rw [assemble_read _ _ _ _ hj]
    exact output_block a hp hj

theorem forward_maps (a : Matching W T R C) :
    Maps M W.outcomes T.outcomes (forward W T R C) :=
  maps_graph (assembleV T R C (V.root M)) fun _ h =>
    (mem_tuples _ _ _).mpr (assemble_at a ((mem_tuples _ _ _).mp h))

theorem forward_random (W : Word M) (C R : M.obj) (hp : M.mem p W.outcomes) (h : T.site j t) :
    read M (read M (read M (forward W T R C) p) j.v) t =
      attachDegree (T.par j t) (read M (read M p (whichBlock R j t).v) (whichRow R j t)) := by
  rw [forward,rd_graph (assembleV _ _ _ (V.root M)) hp,assemble_read _ _ _ _ h.1,
    newBlock,ite_eq_left h.2.1,rd_graph (newRowV _ _ (V.const _) (Num.const _) (V.root M)) h.2.2]
  rfl

theorem forward_category (W : Word M) (C R : M.obj) (hp : M.mem p W.outcomes) (h : T.cat j) :
    read M (read M (forward W T R C) p) j.v = read M p (whichCat C j).v := by
  rw [forward,rd_graph (assembleV _ _ _ (V.root M)) hp,assemble_read _ _ _ _ h.1,
    newBlock,ite_eq_right h.2]

theorem forward_parameter (a : Matching W T R C) (hp : M.mem p W.outcomes)
    (h : T.site j t) (z : Real M)
    (e : read M p (whichBlock R j t).v =
      vector M (W.rows (whichBlock R j t)) (read M W.params (whichBlock R j t).v) z) :
    read M (read M (read M (forward W T R C) p) j.v) t =
      degree (join (T.par j t) (row M z (asN M (whichRow R j t)))) := by
  have b := (a.random j t h).2.2
  rw [forward_random W C R hp h,e,vector_get _ _ b.1.2.2]
  exact attach_translate b.2 _

end IU891.Ordered
