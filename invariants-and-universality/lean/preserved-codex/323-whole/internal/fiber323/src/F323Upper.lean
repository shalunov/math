import F323Trace
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


def marks (M : Model.{u}) (n w : M.obj) :=
  cut M (IU323.C M) fun z => ∃ i x, M.mem i n ∧ M.mem x (read M w i) ∧ IU323.zip M i x = z

theorem markAt : M.mem z (marks M n w) ↔
    ∃ i x, M.mem i n ∧ M.mem x (read M w i) ∧ IU323.zip M i x = z := by
  unfold marks; rw [mem_cut _ (by trFO)]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,_,_,rfl⟩ := h; exact IU323.zipC _ _,h⟩⟩

theorem markSub (n w : M.obj) : M.sub (marks M n w) (IU323.rect M n (supp M n w)) := by
  intro z hz
  obtain ⟨i,x,hi,hx,rfl⟩ := markAt.mp hz
  exact IU323.memRect.mpr ⟨i,x,hi,inSupp.mpr ⟨i,hi,hx⟩,rfl⟩

theorem markRows (r : M.sub n M.omega) (p : Tuple M n w) (q : Tuple M n v)
    (h : marks M n w = marks M n v) (hi : M.mem i n) : M.sub (read M w i) (read M v i) := by
  intro x hx
  have j : M.mem (IU323.zip M i x) (marks M n w) := markAt.mpr ⟨_,_,hi,hx,rfl⟩
  rw [h] at j
  obtain ⟨k,y,hk,hy,e⟩ := markAt.mp j
  obtain ⟨rfl,rfl⟩ := IU323.zip_inj (IU323.numC ⟨k,r _ hk⟩) ((q.2 _ hk).1 _ hy)
    (IU323.numC ⟨i,r _ hi⟩) ((p.2 _ hi).1 _ hx) e
  exact hy

def codes (M : Model.{u}) (o : Bool) (n : M.obj) := if o then marks M n else traces M n
def bound (M : Model.{u}) (o : Bool) (n : M.obj) := if o then IU323.rect M n else pool M n
variable {o : Bool}

theorem dcode (o : Bool) (n : M.obj) : V (base M) (codes M o n) := by
  cases o
  · exact dtraces _
  · change V _ (marks M _); unfold marks IU323.C; trFO

theorem codesIn (o : Bool) (n w : M.obj) :
    M.sub (codes M o n (repr M o n w)) (bound M o n (supp M n w)) := by
  cases o
  · exact inPool _ _
  · exact markSub _ _

theorem boundCount (o : Bool) (s : Small M n) (c : IU323.Count M U) :
    IU323.Count M (bound M o n U) := by
  cases o
  · exact poolCount s c
  · exact (IU323.rectSmall (cnt s) c).2

theorem codesSmall (o : Bool) (s : Small M n) (p : Tuple M n w) :
    IU323.Small M (codes M o n (repr M o n w)) := by
  refine ⟨?_,(boundCount o s (support s p).2).sub (codesIn _ _ _)⟩
  intro z hz
  cases o
  · obtain ⟨_,_,_,_,rfl⟩ := traceAt.mp (show M.mem z (traces M n (rows M n w)) from hz)
    exact IU323.zipC _ _
  · obtain ⟨_,_,_,_,rfl⟩ := markAt.mp (show M.mem z (marks M n w) from hz)
    exact IU323.zipC _ _

theorem recover (o : Bool) (s : Small M n) (r : M.sub n M.omega) (p : Tuple M n w)
    (q : Tuple M n v) (h : codes M o n (repr M o n w) = codes M o n (repr M o n v)) :
    repr M o n w = repr M o n v := by
  cases o
  · exact subeq (traceRows s r p q h) (traceRows s r q p h.symm)
  · exact canonical p.1 q.1 fun _ hi =>
      subeq (markRows r p q h hi) (markRows r q p h.symm hi)

def Level (M : Model.{u}) (o : Bool) (n a : M.obj) (P : M.obj → Prop) :=
  ∀ z, M.mem z a ↔ ∃ w, P w ∧ z = repr M o n w

variable {P : M.obj → Prop} {m : N M}

theorem upperX (l : Level M o m.v a P) (p : ∀ w, P w → Tuple M m.v w) :
    IU323.Emb M a (IU323.X M) := by
  refine IU323.emb (IU323.vpad (dcode o m.v)) ⟨?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := (l _).mp hx
    exact IU323.padX (codesSmall o (nsmall m) (p w hw)).2
  intro x y hx hy e
  obtain ⟨w,hw,rfl⟩ := (l _).mp hx
  obtain ⟨v,hv,rfl⟩ := (l _).mp hy
  exact recover o (nsmall m) (numSub m) (p _ hw) (p _ hv)
    (IU323.pad_inj (codesSmall o (nsmall m) (p _ hw)) (codesSmall o (nsmall m) (p _ hv)) e)

theorem upperC (l : Level M o m.v a P) (p : ∀ w, P w → Tuple M m.v w)
    (c : IU323.Count M U) (fixed : ∀ w, P w → supp M m.v w = U) :
    IU323.Emb M a (IU323.C M) := by
  obtain ⟨L,h⟩ := boundCount o (nsmall m) c
  have sub (w : M.obj) (hw : P w) :
      M.sub (codes M o m.v (repr M o m.v w)) (bound M o m.v U) := by
    rw [← fixed _ hw]; exact codesIn _ _ _
  refine IU323.emb (IU323.vpattern L (dcode o m.v)) ⟨fun _ _ => IU323.patternC _ _,?_⟩
  intro x y hx hy e
  obtain ⟨w,hw,rfl⟩ := (l _).mp hx
  obtain ⟨v,hv,rfl⟩ := (l _).mp hy
  exact recover o (nsmall m) (numSub m) (p _ hw) (p _ hv)
    (IU323.pattern_inj h (sub _ hw) (sub _ hv) e)

end Fiber323
