import CEBook
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {T u e K P r s w v : M.obj} {i j : Tag M T u}
def tuples (M : Model.{u}) (n : M.obj) :=
  cut M (M.power (prod M n (M.power (M.power M.omega)))) (Tuple M n)
theorem mem_tuples (n w : M.obj) : M.mem w (tuples M n) ↔ Tuple M n w := by
  rw [tuples,mem_cut _ (by so)]
  refine ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr ?_,h⟩⟩
  intro t ht
  rw [h.1,graph,mem_img _ (by qo)] at ht
  obtain ⟨x,hx,rfl⟩ := ht
  exact (at_prod _ _ _ _).mpr ⟨hx,(M.power_spec _ _).mpr (h.2 x hx).1⟩
theorem dtuples (p : V A f) : V A (fun t => tuples M (f t)) := by unfold tuples; so

def domain (M : Model.{u}) (T u : M.obj) :=
  M.sUnion (img M T fun i => img M (tuples M (ar M u i).v) fun w => M.ordered i w)
def arg (M : Model.{u}) (u i w : M.obj) :=
  token M i (shape M (ar M u i).v w)
def pass (M : Model.{u}) (u P i w j v : M.obj) :=
  ∃ r, M.atPair P (M.ordered (arg M u i w) (arg M u j v)) r ∧
    Hits M (ar M u i).v (ar M u j).v w v r
def answer (M : Model.{u}) (T u P i w : M.obj) :=
  cut M (domain M T u) fun z => pass M u P i w (fst M z) (snd M z)
def coding (M : Model.{u}) (T u P : M.obj) :=
  graph M T fun i => graph M (tuples M (ar M u i).v) (answer M T u P i)
theorem dpass (u P : M.obj) (p : V A f) (q : V A g) (s : V A h) (t : V A k) :
    D A (fun a => pass M u P (f a) (g a) (h a) (k a)) := by
  unfold pass Hits arg token ar; bk
theorem dansw (T u P : M.obj) (p : V A f) (q : V A g) :
    V A (fun a => answer M T u P (f a) (g a)) := by
  unfold answer; apply dcut; · bk
  apply dpass <;> bk

theorem mem_dom (T u z : M.obj) :
    M.mem z (domain M T u) ↔ ∃ i w, M.mem i T ∧ Tuple M (ar M u i).v w ∧ z = M.ordered i w := by
  let f := fun i => img M (tuples M (ar M u i).v) (M.ordered i)
  have d : V (base M) f := by
    unfold f ar; repeat' first | bstep | with_reducible apply dtuples
  have g (i : M.obj) : V (base M) (M.ordered i) := by bk
  rw [domain,M.union_spec]
  constructor
  · rintro ⟨v,h,hz⟩; obtain ⟨i,hi,rfl⟩ := (mem_img _ d _).mp h
    obtain ⟨w,hw,rfl⟩ := (mem_img _ (g i) z).mp hz
    exact ⟨i,w,hi,(mem_tuples _ _).mp hw,rfl⟩
  · rintro ⟨i,w,hi,hw,rfl⟩
    exact ⟨_,(mem_img _ d _).mpr ⟨i,hi,rfl⟩,(mem_img _ (g i) _).mpr
      ⟨w,(mem_tuples _ _).mpr hw,rfl⟩⟩
theorem tag_DOM (h : Presents i.X w) : M.mem (M.ordered i.i w) (domain M T u) :=
  (mem_dom _ _ _).mpr ⟨_,_,i.valid,by rw [← i.rank]; exact h.1,rfl⟩
theorem dom_tag (h : M.mem z (domain M T u)) :
    ∃ (i : Tag M T u) (w : M.obj), Presents i.X w ∧ z = M.ordered i.i w := by
  obtain ⟨i,w,hi,hw,rfl⟩ := (mem_dom _ _ _).mp h
  exact ⟨⟨i,hi,actual (ar M u i) w,rfl⟩,w,⟨hw,rfl⟩,rfl⟩
theorem pass_iff (p : Presents i.X w) (q : Presents j.X v) :
    pass M u P i.i w j.i v ↔ Match M P i j w v := by
  unfold pass arg Match allowed name
  rw [← i.rank,← j.rank,p.2,q.2]

theorem answer_at (p : Presents i.X w) (q : Presents j.X v) :
    M.mem (M.ordered j.i v) (answer M T u P i.i w) ↔ Match M P i j w v := by
  rw [answer,mem_cut _ (by apply dpass <;> bk),fst_ord,snd_ord,and_iff_right (tag_DOM q)]
  exact pass_iff p q
theorem answer_sub (T u P i w : M.obj) : M.sub (answer M T u P i w) (domain M T u) := by
  intro z hz; rw [answer,mem_cut _ (by apply dpass <;> bk)] at hz; exact hz.1

theorem eval_code (p : Presents i.X w) :
    read M (field M (coding M T u P) i) w = answer M T u P i.i w := by
  have d : V (base M) (fun j => graph M (tuples M (ar M u j).v) (answer M T u P j)) := by
    apply dgraph
    · apply dtuples; unfold ar; so
    · apply dansw <;> bk
  unfold field coding
  rw [read_graph d i.valid]
  apply read_graph (p:=answer M T u P i.i) (dansw _ _ _ (V.const _) (V.root _))
  rw [mem_tuples,← i.rank]; exact p.1

theorem Book.converse (B : Book M T u K P) (p : Presents i.X w) (q : Presents j.X v) :
    read M (field M (coding M T u P) i) w = read M (field M (coding M T u P) j) v ↔
      Match M P i j w v := by
  rw [eval_code p,eval_code q]
  constructor
  · intro h
    apply (answer_at p q).mp
    rw [h]
    exact (answer_at q q).mpr (B.refl q)
  · intro h
    apply M.ext; intro z
    by_cases t : M.mem z (domain M T u)
    · obtain ⟨k,x,hx,rfl⟩ := dom_tag t
      rw [answer_at p hx,answer_at q hx]
      exact ⟨fun e => B.trans (B.sym h) e,fun e => B.trans h e⟩
    · exact ⟨fun e => (t (answer_sub _ _ _ _ _ z e)).elim,
        fun e => (t (answer_sub _ _ _ _ _ z e)).elim⟩

theorem Book.converse_on_copy (B : Book M T u K P)
    (copy : ∀ (n : N M) w, Tuple M n.v w → Full M n.v (liftTuple M e n.v w))
    (pres : ∀ (n m : N M) w v, Tuple M n.v w → Tuple M m.v v →
      joint M n.v m.v (liftTuple M e n.v w) (liftTuple M e m.v v) = joint M n.v m.v w v)
    (p : Presents i.X w) (q : Presents j.X v) :
    agrees M e (field M (coding M T u P) i) (field M (coding M T u P) j) i.X.n.v j.X.n.v w v ↔
    ∃ r, allowed M P i j r ∧ Rule i.X j.X (kern M K i) (kern M K j) r w v := by
  have same {X : Form M} {w : M.obj} (h : Presents X w) :
      Presents X (liftTuple M e X.n.v w) := by
    refine ⟨(copy _ _ h.1).1,?_⟩
    have t := in_joint X.n.v X.n.v (liftTuple M e X.n.v w) (liftTuple M e X.n.v w)
    have eq := (pres _ _ _ _ h.1 h.1).trans (diag_joint h)
    rw [eq] at t
    apply subeq
    · intro x hx; obtain ⟨y,k⟩ := (projects t).1 x hx; exact ((at_diag _ _ _).mp k).1
    · intro x hx
      have k := (at_diag X.car x x).mpr ⟨hx,rfl⟩
      rw [← eq] at k
      exact ((at_joint _ _ _ _ _ _).mp k).1
  unfold agrees ans
  rw [B.converse (same p) (same q),← B.graphRule p q,B.covers,B.covers,pres _ _ _ _ p.1 q.1]
end CE321
