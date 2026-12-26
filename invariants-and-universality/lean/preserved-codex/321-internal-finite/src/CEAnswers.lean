import CETriple
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {X Y : Form M} {r s w v : M.obj}

theorem Presents.actualEq (h : Presents X w) : actual X.n w = X := by
  cases X with
  | mk n car bounds bot top inf =>
    change Tuple M n.v w ∧ shape M n.v w = car at h
    obtain ⟨_,rfl⟩ := h
    rfl
theorem presentedLink (p : Presents X w) (q : Presents Y v) :
    Link X Y (joint M X.n.v Y.n.v w v) := by
  have h := joint_link X.n Y.n w v
  rwa [p.actualEq,q.actualEq] at h
theorem diag_joint (p : Presents X w) :
    joint M X.n.v X.n.v w w = diag M X.car := by
  have e := presentedLink p p
  have s : M.sub (joint M X.n.v X.n.v w w) (diag M X.car) := by
    apply ((diag_link X).test _ _).mpr
    intro z hz
    exact (at_diag _ _ _).mpr ⟨p.2 ▸ (in_shape X.n.v w).2.2.2 z hz,rfl⟩
  apply subeq s
  apply (diag_link X).mono
  intro x y h
  obtain ⟨hx,rfl⟩ := (at_diag _ _ _).mp h
  obtain ⟨u,hu⟩ := e.left _ hx
  have eq := ((at_diag _ _ _).mp (s _ hu)).2
  exact eq.symm ▸ hu
theorem rev_joint (p : Presents X w) (q : Presents Y v) :
    joint M Y.n.v X.n.v v w = flip M X.car Y.car (joint M X.n.v Y.n.v w v) := by
  have a := presentedLink p q
  have b := presentedLink q p
  have h := (a.rev.test v w).mpr fun z hz => a.flipAt.mpr ((in_joint _ _ _ _).2.2.2 z hz)
  have k := (b.rev.test w v).mpr fun z hz => b.flipAt.mpr ((in_joint _ _ _ _).2.2.2 z hz)
  exact subeq h (a.rev.mono fun _ _ e => b.flipAt.mp (k _ (a.flipAt.mp e)))

def liftTuple (M : Model.{u}) (e n w : M.obj) :=
  graph M n (fun i => read M e (read M w i))
def ans (M : Model.{u}) (e f n w : M.obj) := read M f (liftTuple M e n w)
def agrees (M : Model.{u}) (e f g n m w v : M.obj) :=
  ans M e f n w = ans M e g m v
def Accepted (M : Model.{u}) (e f g n m a b r : M.obj) :=
  ∃ w v, Tuple M n w ∧ shape M n w = a ∧ Tuple M m v ∧ shape M m v = b ∧
    joint M n m w v = r ∧ agrees M e f g n m w v
def Uniform (M : Model.{u}) (e f g n m : M.obj) :=
  ∀ w v w' v', Tuple M n w → Tuple M m v → Tuple M n w' → Tuple M m v' →
    joint M n m w v = joint M n m w' v' →
    (agrees M e f g n m w v ↔ agrees M e f g n m w' v')

theorem dans (p : V A f) (q : V A g) (t : V A h) (u : V A k) :
    V A (fun i => ans M (f i) (g i) (h i) (k i)) := by unfold ans liftTuple; so
variable {f₁ f₂ f₃ : Γ → M.obj}
theorem daccept (p : V A f) (q : V A g) (t : V A h) (u : V A k)
    (m : V A l) (i : V A f₁) (j : V A f₂) (s : V A f₃) :
    D A (fun z => Accepted M (f z) (g z) (h z) (k z) (l z) (f₁ z) (f₂ z) (f₃ z)) := by
  unfold Accepted agrees
  repeat' first | shstep | with_reducible apply djoint | with_reducible apply dans

variable {I : Type u} {F : I → Form M} {e : M.obj} {G : I → M.obj} {i j : I}
def tests (F : I → Form M) (e : M.obj) (G : I → M.obj) (i j : I) :=
  Accepted M e (G i) (G j) (F i).n.v (F j).n.v (F i).car (F j).car

theorem validTest (h : tests F e G i j r) : Link (F i) (F j) r := by
  obtain ⟨u,v,a,b,c,d,rfl,_⟩ := h
  exact presentedLink ⟨a,b⟩ ⟨c,d⟩

theorem testEvery (h : Uniform M e (G i) (G j) (F i).n.v (F j).n.v)
    (p : Presents (F i) w) (q : Presents (F j) v)
    (t : joint M (F i).n.v (F j).n.v w v = r) :
    tests F e G i j r ↔ agrees M e (G i) (G j) (F i).n.v (F j).n.v w v := by
  refine ⟨?_,fun g => ⟨w,v,p.1,p.2,q.1,q.2,t,g⟩⟩
  rintro ⟨u,z,a,_,b,_,l,d⟩
  exact (h u z w v a b p.1 q.1 (l.trans t.symm)).mp d

theorem fromAnswers (F : I → Form M) (e : M.obj) (G : I → M.obj)
    (h : ∀ i j, Uniform M e (G i) (G j) (F i).n.v (F j).n.v) :
    Laws F (tests F e G) := by
  refine ⟨?_,fun t => validTest t,?_,?_,?_⟩
  · intro i j; unfold tests; apply daccept <;> so
  · intro i
    obtain ⟨u,_,p,_⟩ := realize2 (diag_link (F i))
    exact (testEvery (h i i) p p (diag_joint p)).mpr rfl
  · intro i j r t
    obtain ⟨u,v,a,b,c,d,rfl,g⟩ := t
    have p : Presents (F i) u := ⟨a,b⟩
    have q : Presents (F j) v := ⟨c,d⟩
    exact (testEvery (h j i) q p (rev_joint p q)).mpr (Eq.symm g)
  · intro i j k r s t a b c d
    obtain ⟨u,v,w,p,q,l,m,n,o,_⟩ := realize3 (validTest a) (validTest b) c d
    exact (testEvery (h i k) p l o).mpr
      (Eq.trans ((testEvery (h i j) p q m).mp a) ((testEvery (h j k) q l n).mp b))

def Rule (X Y : Form M) (k l r w v : M.obj) :=
  ∀ z, M.sub z M.omega →
    M.atPair (induced M X.car Y.car k l r)
      (fiber M X.car k (col M X.n.v w z)) (fiber M Y.car l (col M Y.n.v v z))

theorem Link.rule (h : Link X Y r) (m : Kernel X a) (n : Kernel Y b)
    (sat : Saturated M a b r) (p : Presents X w) (q : Presents Y v) :
    Rule X Y a b r w v ↔ M.sub (joint M X.n.v Y.n.v w v) r := by
  rw [h.test]; unfold Rule Hits
  exact forall_congr' fun z => forall_congr' fun hz =>
    h.inducedAt m n sat (p.2 ▸ (in_shape X.n.v w).2.2.2 z hz)
      (q.2 ▸ (in_shape Y.n.v v).2.2.2 z hz)

theorem classifies (h : ∀ i j, Uniform M e (G i) (G j) (F i).n.v (F j).n.v)
    (p : Presents (F i) w) (q : Presents (F j) v) :
    agrees M e (G i) (G j) (F i).n.v (F j).n.v w v ↔
    ∃ r, Permitted F (tests F e G) i j r ∧
      Rule (F i) (F j) (theta F (tests F e G) i) (theta F (tests F e G) j) r w v := by
  have L := fromAnswers F e G h
  rw [← testEvery (h i j) p q rfl]
  constructor
  · intro a
    obtain ⟨r,b,c⟩ := L.saturate a
    exact ⟨r,b,((L.valid b.1).rule (L.ker i) (L.ker j) b.2 p q).mpr c⟩
  · rintro ⟨r,b,c⟩
    exact L.down b.1 (presentedLink p q) (((L.valid b.1).rule (L.ker i) (L.ker j) b.2 p q).mp c)
end CE321
