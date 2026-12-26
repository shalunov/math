import CEFilters
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def ar (M : Model.{u}) (u i : M.obj) := asN M (read M u i)
structure Tag (M : Model.{u}) (T u : M.obj) where
  i : M.obj
  valid : M.mem i T
  X : Form M
  rank : X.n = ar M u i

variable {T u e f₀ K P r s w v : M.obj}
def token (M : Model.{u}) (i a : M.obj) := M.ordered i a
def name (i : Tag M T u) := token M i.i i.X.car
def field (M : Model.{u}) {T u : M.obj} (f : M.obj) (i : Tag M T u) := read M f i.i
def allowed (M : Model.{u}) {T u : M.obj} (P : M.obj) (i j : Tag M T u) (r : M.obj) :=
  M.atPair P (M.ordered (name i) (name j)) r
def kern (M : Model.{u}) {T u : M.obj} (K : M.obj) (i : Tag M T u) := read M K (name i)

/-- Isomorphisms are stored by their full preimages on the original
carriers. This keeps composition typed even when two map arities differ. -/
structure Book (M : Model.{u}) (T u K P : M.obj) : Prop where
  kernel : ∀ i : Tag M T u, Kernel i.X (kern M K i)
  link : ∀ {i j : Tag M T u} {r}, allowed M P i j r → Link i.X j.X r
  sat : ∀ {i j : Tag M T u} {r}, allowed M P i j r → Saturated M (kern M K i) (kern M K j) r
  sound : ∀ {i j : Tag M T u} {r}, allowed M P i j r → Sound M (kern M K i) (kern M K j) r
  id : ∀ i : Tag M T u, allowed M P i i (kern M K i)
  inv : ∀ {i j : Tag M T u} {r}, allowed M P i j r → allowed M P j i (flip M i.X.car j.X.car r)
  comp : ∀ {i j k : Tag M T u} {r s}, allowed M P i j r → allowed M P j k s →
    allowed M P i k (mul M i.X.car k.X.car r s)

variable {i j k : Tag M T u}
def Match (M : Model.{u}) {T u : M.obj} (P : M.obj) (i j : Tag M T u) (w v : M.obj) :=
  ∃ r, allowed M P i j r ∧ Hits M i.X.n.v j.X.n.v w v r
def Covered (M : Model.{u}) {T u : M.obj} (P : M.obj) (i j : Tag M T u) (r : M.obj) :=
  ∃ s, allowed M P i j s ∧ M.sub r s
variable (B : Book M T u K P)
include B
theorem Book.iso (h : allowed M P i j r) :
    Iso M (quot M i.X.car (kern M K i)) (quot M j.X.car (kern M K j))
      (qmeet M i.X.car (kern M K i)) (qmeet M j.X.car (kern M K j))
      (induced M i.X.car j.X.car (kern M K i) (kern M K j) r) :=
  (B.link h).iso (B.kernel i) (B.kernel j) (B.sat h) (B.sound h)

theorem Book.refl (p : Presents i.X w) : Match M P i i w w :=
  ⟨_,B.id i,fun z hz => (B.kernel i).refl _ (p.2 ▸ (in_shape _ _).2.2.2 z hz)⟩
theorem Book.sym (h : Match M P i j w v) : Match M P j i v w := by
  obtain ⟨_,d,e⟩ := h
  exact ⟨_,B.inv d,fun z hz => (B.link d).flipAt.mpr (e z hz)⟩
theorem Book.trans (h : Match M P i j w v) (g : Match M P j k v x) :
    Match M P i k w x := by
  obtain ⟨_,d,e⟩ := h; obtain ⟨_,l,t⟩ := g
  exact ⟨_,B.comp d l,fun z hz => ((B.link d).mulAt (B.link l)).mpr ⟨_,e z hz,t z hz⟩⟩
theorem Book.covers :
    Match M P i j w v ↔ Covered M P i j (joint M i.X.n.v j.X.n.v w v) :=
  exists_congr fun _ => and_congr_right fun h => ((B.link h).test _ _).symm
theorem Book.graphRule (p : Presents i.X w) (q : Presents j.X v) :
    Match M P i j w v ↔
    ∃ r, allowed M P i j r ∧ Rule i.X j.X (kern M K i) (kern M K j) r w v := by
  rw [B.covers]
  exact exists_congr fun _ => and_congr_right fun h =>
    ((B.link h).rule (B.kernel i) (B.kernel j) (B.sat h) p q).symm

theorem Book.recoverKernel (h : Covered M P i i r) (d : Refl M i.X.car r) :
    M.sub r (kern M K i) := by
  obtain ⟨s,e,k⟩ := h
  intro z hz
  obtain ⟨x,y,hx,_,rfl⟩ := (mem_prod _ _ _).mp ((B.link e).typed _ (k _ hz))
  exact (B.sound e x x x y (k _ (d x hx)) (k _ hz)).mp ((B.kernel i).refl _ hx)
theorem Book.recoverIso (p : Link i.X j.X r)
    (sat : Saturated M (kern M K i) (kern M K j) r) :
    Covered M P i j r ↔ allowed M P i j r := by
  refine ⟨?_,fun h => ⟨r,h,subrefl _⟩⟩
  rintro ⟨s,hs,h⟩
  have eq : s = r := by
    apply subeq _ h
    apply (B.link hs).mono
    intro x y k
    have hx := ((B.link hs).at k).1
    obtain ⟨t,l⟩ := p.left x hx
    have d := (B.kernel i).refl _ hx
    exact sat x t x y l d ((B.sound hs x t x y (h _ l) k).mp d)
  rwa [← eq]
theorem Book.testIso (p : Link i.X j.X r)
    (sat : Saturated M (kern M K i) (kern M K j) r) :
    ∃ w v, Presents i.X w ∧ Presents j.X v ∧ joint M i.X.n.v j.X.n.v w v = r ∧
      (Match M P i j w v ↔ allowed M P i j r) := by
  obtain ⟨w,v,l,k,h⟩ := realize2 p
  exact ⟨w,v,l,k,h,by rw [B.covers,h,B.recoverIso p sat]⟩
omit B

def shapesBound (M : Model.{u}) := M.power (M.power M.omega)
def keys (M : Model.{u}) (T : M.obj) := prod M T (shapesBound M)
def relationsBound (M : Model.{u}) :=
  M.power (prod M (M.power M.omega) (M.power M.omega))
theorem Form.realSub (X : Form M) : M.sub X.car (M.power M.omega) := by
  intro z hz
  have d := (M.power_spec _ _).mp (X.bounds _ hz)
  apply (M.power_spec _ _).mpr
  intro y hy
  have e := d y hy
  have t : M.isTrans M.omega := by
    intro a ha b hb
    let n : N M := ⟨a,ha⟩
    have j (m : N M) : M.sub m.v M.omega := by
      apply D.ind (r:=fun k => M.sub k.v M.omega) _ (emsub _) _ m
      · ob
      intro k ih x hx
      rcases (mem_add k.v k.v x).mp hx with h|rfl
      · exact ih _ h
      · exact k.ok
    exact j n b hb
  exact t _ X.n.ok _ e
theorem keymem (i : Tag M T u) : M.mem (name i) (keys M T) :=
  (at_prod _ _ _ _).mpr ⟨i.valid,(M.power_spec _ _).mpr i.X.realSub⟩
theorem relmem {X Y : Form M} (p : Link X Y r) : M.mem r (relationsBound M) :=
  (M.power_spec _ _).mpr (p.mono fun _ _ h =>
    (at_prod _ _ _ _).mpr ⟨X.realSub _ (p.at h).1,Y.realSub _ (p.at h).2⟩)

def acceptAt (M : Model.{u}) (u e f i j : M.obj) :=
  Accepted M e (read M f (fst M i)) (read M f (fst M j))
    (ar M u (fst M i)).v (ar M u (fst M j)).v (snd M i) (snd M j)
def kAt (M : Model.{u}) (u e f i : M.obj) :=
  greatestCode M (snd M i) (acceptAt M u e f i i)
def kBook (M : Model.{u}) (T u e f : M.obj) := graph M (keys M T) (kAt M u e f)
def pBook (M : Model.{u}) (T u e f : M.obj) :=
  rel M (prod M (keys M T) (keys M T)) (relationsBound M) fun a r =>
    acceptAt M u e f (fst M a) (snd M a) r ∧
    Saturated M (kAt M u e f (fst M a)) (kAt M u e f (snd M a)) r

theorem dfst (p : V A f) : V A (fun i => fst M (f i)) := fstDef M p
theorem dsnd (p : V A f) : V A (fun i => snd M (f i)) := sndDef M p
syntax "bstep" : tactic
macro_rules
  | `(tactic| bstep) => `(tactic| first
    | shstep | with_reducible apply dfst | with_reducible apply dsnd
    | with_reducible apply djoint | with_reducible apply dans | with_reducible apply daccept)
macro "bk" : tactic => `(tactic| repeat' bstep)

theorem dkAt (u e f₀ : M.obj) (p : V A f) :
    V A (fun i => kAt M u e f₀ (f i)) := by
  unfold kAt greatestCode Refl acceptAt ar; bk

abbrev forms (M : Model.{u}) (T u : M.obj) := @Tag.X M T u
def evaluations (M : Model.{u}) (T u e f : M.obj) :=
  tests (forms M T u) e (field M f)
theorem lookup (i j : Tag M T u) :
    acceptAt M u e f₀ (name i) (name j) = evaluations M T u e f₀ i j := by
  simp only [acceptAt,name,token,fst_ord,snd_ord,evaluations,tests,forms,field,i.rank,j.rank]
theorem klook (i : Tag M T u) :
    kAt M u e f₀ (name i) = theta (forms M T u) (evaluations M T u e f₀) i := by
  rw [kAt,lookup]; simp only [name,token,snd_ord,theta,forms]
theorem kernel_lookup (i : Tag M T u) :
    kern M (kBook M T u e f₀) i = theta (forms M T u) (evaluations M T u e f₀) i :=
  (read_graph (p:=kAt M u e f₀) (dkAt _ _ _ (V.root _)) (keymem i)).trans (klook i)
theorem permit_lookup :
    allowed M (pBook M T u e f₀) i j r ↔
      Permitted (forms M T u) (evaluations M T u e f₀) i j r := by
  unfold allowed pBook
  rw [at_rel _ _ _ _ (by
    unfold acceptAt ar Saturated
    repeat' first | bstep | with_reducible apply dkAt)]
  rw [fst_ord,snd_ord,lookup,klook,klook]
  exact ⟨fun h => h.2.2,fun h => ⟨(at_prod _ _ _ _).mpr ⟨keymem i,keymem j⟩,
    relmem (validTest h.1),h⟩⟩

def Coherent (M : Model.{u}) (T u e f : M.obj) :=
  ∀ i j, M.mem i T → M.mem j T →
    Uniform M e (read M f i) (read M f j) (ar M u i).v (ar M u j).v
theorem coherentTags (h : Coherent M T u e f₀) (i j : Tag M T u) :
    Uniform M e (field M f₀ i) (field M f₀ j) i.X.n.v j.X.n.v := by
  rw [i.rank,j.rank]; exact h _ _ i.valid j.valid
theorem buildBook (h : Coherent M T u e f₀) :
    Book M T u (kBook M T u e f₀) (pBook M T u e f₀) := by
  have L := fromAnswers (forms M T u) e (field M f₀) (coherentTags h)
  constructor
  · intro i; rw [kernel_lookup]; exact L.ker i
  · intro i j r t; exact L.valid (permit_lookup.mp t).1
  · intro i j r t; rw [kernel_lookup,kernel_lookup]; exact (permit_lookup.mp t).2
  · intro i j r t; rw [kernel_lookup,kernel_lookup]; exact L.sound (permit_lookup.mp t).1
  · intro i; rw [kernel_lookup,permit_lookup]; exact L.identity i
  · intro i j r t; exact permit_lookup.mpr (L.inverse (permit_lookup.mp t))
  · intro i j k r s t g; exact permit_lookup.mpr (L.compose (permit_lookup.mp t) (permit_lookup.mp g))

theorem formula (h : Coherent M T u e f₀) (p : Presents i.X w) (q : Presents j.X v) :
    agrees M e (field M f₀ i) (field M f₀ j) i.X.n.v j.X.n.v w v ↔
    ∃ r, allowed M (pBook M T u e f₀) i j r ∧
      Rule i.X j.X (kern M (kBook M T u e f₀) i) (kern M (kBook M T u e f₀) j) r w v := by
  rw [kernel_lookup,kernel_lookup]
  simp only [permit_lookup]
  exact classifies (F:=forms M T u) (G:=field M f₀) (i:=i) (j:=j) (coherentTags h) p q
end CE321
