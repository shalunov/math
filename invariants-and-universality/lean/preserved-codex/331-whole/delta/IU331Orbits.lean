import IU331Alignment

/-! Internal bijections of the actual finite position set, including
nonstandard finite arities. A reindexing acts on columns by inverse image. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : Γ → M.obj} {x y z s t Y f j e i I p q w n r u v B l : M.obj}
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

def Perm (M : Model.{u}) (n p : M.obj) :=
  On M n p ∧ Injects M n p ∧ (∀ a, M.mem a n → M.mem (read M p a) n) ∧
  ∀ b, M.mem b n → ∃ a, M.mem a n ∧ read M p a = b
def pull (M : Model.{u}) (n p x : M.obj) := cut M n fun a => M.mem (read M p a) x
def move (M : Model.{u}) (n p B : M.obj) := CE321.img M B (pull M n p)
def orbit (M : Model.{u}) (n B : M.obj) := cut M (M.power (M.power n)) fun C =>
  ∃ p, Perm M n p ∧ C = move M n p B

theorem dPerm (h : V A a) (k : V A b) : D A (fun x => Perm M (a x) (b x)) := by
  unfold Perm; obj311
theorem vPull (h : V A a) (k : V A b) (g : V A c) :
    V A (fun x => pull M (a x) (b x) (c x)) := by unfold pull; obj311
theorem vMove (h : V A a) (k : V A b) (g : V A c) :
    V A (fun x => move M (a x) (b x) (c x)) := by
  unfold move; repeat' first | with_reducible apply CE321.dimg | with_reducible apply vPull | step311
theorem vOrbit (h : V A a) (k : V A b) :
    V A (fun x => orbit M (a x) (b x)) := by
  unfold orbit; repeat' first | with_reducible apply dPerm | with_reducible apply vMove | step311

theorem pulled (n p x a : M.obj) :
    M.mem a (pull M n p x) ↔ M.mem a n ∧ M.mem (read M p a) x :=
  mem_cut _ (p:=fun a => M.mem (read M p a) x) (by fo) _
theorem moved (n p B y : M.obj) :
    M.mem y (move M n p B) ↔ ∃ x, M.mem x B ∧ y = pull M n p x :=
  CE321.mem_img _ (vPull (.const _) (.const _) (V.root M)) _
theorem pull_bound (n p x : M.obj) : M.sub (pull M n p x) n :=
  fun _ h => ((pulled _ _ _ _).mp h).1
theorem pull_zero (n p : M.obj) : pull M n p M.empty = M.empty :=
  M.ext _ _ fun _ => iff_of_false (fun h => M.empty_spec _ ((pulled _ _ _ _).mp h).2)
    (M.empty_spec _)
theorem pull_top (P : Perm M n p) : pull M n p n = n :=
  CE321.subeq (pull_bound _ _ _) fun a ha => (pulled _ _ _ _).mpr ⟨ha,P.2.2.1 a ha⟩
theorem pull_cap (n p x y : M.obj) :
    pull M n p (CE321.cap M x y) = CE321.cap M (pull M n p x) (pull M n p y) := by
  apply M.ext
  intro a
  rw [pulled,CE321.mem_cap,CE321.mem_cap,pulled,pulled]
  exact ⟨fun ⟨h,u,v⟩ => ⟨⟨h,u⟩,h,v⟩,fun ⟨⟨h,u⟩,_,v⟩ => ⟨h,u,v⟩⟩

theorem in_orbit (n B y : M.obj) :
    M.mem y (orbit M n B) ↔ ∃ p, Perm M n p ∧ y = move M n p B := by
  rw [orbit,mem_cut _ (by repeat' first | with_reducible apply dPerm | with_reducible apply vMove | step311)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨p,_,rfl⟩ := h
  apply (M.power_spec _ _).mpr
  intro a ha
  obtain ⟨x,_,rfl⟩ := (moved _ _ _ _).mp ha
  exact (M.power_spec _ _).mpr (pull_bound _ _ _)

theorem power_move (P : Perm M n p) : move M n p (M.power n) = M.power n := by
  apply M.ext
  intro a
  rw [moved,M.power_spec]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact pull_bound _ _ _
  intro sub
  have r := CE321.mem_img (M:=M) a (f:=read M p) (by fo)
  refine ⟨_,(M.power_spec _ _).mpr ?_,M.ext _ (CE321.img M a (read M p) |> pull M n p) ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (r _).mp hy
    exact P.2.2.1 _ (sub _ hx)
  intro b
  rw [pulled,r]
  refine ⟨fun h => ⟨sub _ h,b,h,rfl⟩,?_⟩
  rintro ⟨k,x,hx,e⟩
  exact (P.2.1 b x k (sub _ hx) e).symm ▸ hx

def Reindex (M : Model.{u}) (n p u v : M.obj) :=
  ∀ a, M.mem a n → read M v a = read M u (read M p a)

theorem rename_closed (P : Perm M n p) (R : Reindex M n p u v) :
    closure M n v = move M n p (closure M n u) := by
  have col (w) : CE321.col M n v w = pull M n p (CE321.col M n u w) := by
    apply M.ext
    intro x
    rw [CE321.mem_col,pulled,CE321.mem_col]
    apply and_congr_right
    intro hx
    rw [R _ hx]
    exact ⟨fun h => ⟨P.2.2.1 _ hx,h⟩,And.right⟩
  have a := inside (M:=M) n u
  have b := inside (M:=M) n v
  apply CE321.subeq
  · intro x h
    refine ((closed _ _ _).mp h).2 _ ⟨⟨(moved _ _ _ _).mpr ⟨_,a.1.1,(pull_zero _ _).symm⟩,
      (moved _ _ _ _).mpr ⟨_,a.1.2.1,(pull_top P).symm⟩,?_⟩,
      fun w => (moved _ _ _ _).mpr ⟨_,a.2 w,col w⟩⟩
    intro y z hy hz
    obtain ⟨r,hr,rfl⟩ := (moved _ _ _ _).mp hy
    obtain ⟨s,hs,rfl⟩ := (moved _ _ _ _).mp hz
    exact (moved _ _ _ _).mpr ⟨_,a.1.2.2 _ _ hr hs,(pull_cap _ _ _ _).symm⟩
  · obtain ⟨D,hD⟩ := sep (M.power n) (p:=fun x => M.mem (pull M n p x) (closure M n v))
      (by apply V.mem _ (.const _); apply vPull <;> fo)
    have k : Contains M n u D := by
      refine ⟨⟨(hD _).mpr ⟨(M.power_spec _ _).mpr (CE321.emsub _),
        by rw [pull_zero]; exact b.1.1⟩,(hD _).mpr ⟨(M.power_spec _ _).mpr (CE321.subrefl _),
        by rw [pull_top P]; exact b.1.2.1⟩,?_⟩,fun w =>
        (hD _).mpr ⟨(M.power_spec _ _).mpr (CE321.col_sub _ _ _),col w ▸ b.2 w⟩⟩
      intro y z hy hz
      obtain ⟨sub,l⟩ := (hD _).mp hy
      exact (hD _).mpr ⟨(M.power_spec _ _).mpr
        (CE321.subtrans (CE321.cap_sub _ _) ((M.power_spec _ _).mp sub)),
        (pull_cap _ _ _ _).symm ▸ b.1.2.2 _ _ l ((hD _).mp hz).2⟩
    intro x hx
    obtain ⟨r,hr,rfl⟩ := (moved _ _ _ _).mp hx
    exact ((hD _).mp (((closed _ _ _).mp hr).2 _ k)).2

theorem same_reindex (P : Perm M n p) (R : Reindex M n p u v) :
    Same M n u ↔ Same M n v := by
  constructor
  · intro h x y hx hy
    rw [R _ hx,R _ hy]
    exact h _ _ (P.2.2.1 _ hx) (P.2.2.1 _ hy)
  · intro h x y hx hy
    obtain ⟨a,ha,rfl⟩ := P.2.2.2 _ hx
    obtain ⟨b,hb,rfl⟩ := P.2.2.2 _ hy
    rw [← R _ ha,← R _ hb]
    exact h _ _ ha hb

theorem inj_reindex (P : Perm M n p) (R : Reindex M n p u v) :
    Injects M n u ↔ Injects M n v := by
  constructor
  · intro h x y hx hy e
    rw [R _ hx,R _ hy] at e
    exact P.2.1 x y hx hy (h _ _ (P.2.2.1 _ hx) (P.2.2.1 _ hy) e)
  · intro h x y hx hy e
    obtain ⟨a,ha,rfl⟩ := P.2.2.2 _ hx
    obtain ⟨b,hb,rfl⟩ := P.2.2.2 _ hy
    rw [← R _ ha,← R _ hb] at e
    exact congrArg (read M p) (h _ _ ha hb e)

theorem equivariant (f : M.obj) (P : Perm M n p) (R : Reindex M n p u v) :
    paint M f n v = move M n p (paint M f n u) := by
  have r (i) : Reindex M n p (rows M f n u i) (rows M f n v i) := by
    intro a ha
    rw [row _ _ _ ha,row _ _ _ (P.2.2.1 _ ha),R _ ha]
  have k (i) : Early M f n u i ↔ Early M f n v i := by
    unfold Early
    exact and_congr_right fun _ => and_congr (not_congr (same_reindex P (r i)))
      (forall_congr' fun j => forall_congr' fun _ => same_reindex P (r j))
  by_cases h : ∃ i, Early M f n u i
  · obtain ⟨i,hi⟩ := h
    rw [chosen hi,chosen ((k i).mp hi)]
    by_cases a : Injects M n (rows M f n u i)
    · rw [ite_eq_left a,ite_eq_left ((inj_reindex P (r i)).mp a)]
      exact rename_closed P (r i)
    rw [ite_eq_right a,ite_eq_right (mt (inj_reindex P (r i)).mpr a),power_move P]
  have hv : ¬ ∃ i, Early M f n v i := fun ⟨i,d⟩ => h ⟨i,(k i).mpr d⟩
  rw [fallback h,fallback hv,power_move P]

/-- Ranges of model tuples are the unordered inputs. -/
def bag (M : Model.{u}) (n t : M.obj) := CE321.img M n (read M t)
theorem vBag (h : V A a) (k : V A b) : V A (fun x => bag M (a x) (b x)) := by
  unfold bag; repeat' first | with_reducible apply CE321.dimg | step311
theorem in_bag (n t x : M.obj) :
    M.mem x (bag M n t) ↔ ∃ a, M.mem a n ∧ x = read M t a :=
  CE321.mem_img n (f:=read M t) (by fo) _

theorem Tuple.reorder (h : Tuple M Y n t) (P : Perm M n p) :
    Tuple M Y n (act M t n p) ∧ bag M n (act M t n p) = bag M n t := by
  have R : Reindex M n p t (act M t n p) := (act_spec _ _ _).2
  refine ⟨⟨(act_spec _ _ _).1,(inj_reindex P R).mp h.2.1,
    fun a ha => by rw [R _ ha]; exact h.2.2 _ (P.2.2.1 _ ha)⟩,M.ext _ _ ?_⟩
  intro z
  rw [in_bag,in_bag]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,P.2.2.1 _ ha,R _ ha⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,rfl⟩ := P.2.2.2 a ha
    exact ⟨_,hb,(R _ hb).symm⟩

def inverse (M : Model.{u}) (s u z : M.obj) :=
  pick M.empty fun x => M.mem x s ∧ read M u x = z
theorem vInverse (s u : M.obj) (h : V A a) : V A (fun x => inverse M s u (a x)) := by
  unfold inverse; apply V.pick (.const _); fo
theorem inverse_at (h : Injects M s u) (a : M.mem z (bag M s u)) :
    M.mem (inverse M s u z) s ∧ read M u (inverse M s u z) = z := by
  obtain ⟨x,hx,rfl⟩ := (in_bag _ _ _).mp a
  have e : inverse M s u (read M u x) = x :=
    pick_spec (p:=fun a => M.mem a s ∧ read M u a = read M u x)
      ⟨hx,rfl⟩ fun _ k => h _ _ k.1 hx k.2
  rw [e]
  exact ⟨hx,rfl⟩

theorem between (h : Tuple M Y n u) (k : Tuple M Y n v) (same : bag M n u = bag M n v) :
    ∃ p, Perm M n p ∧ Reindex M n p u v := by
  obtain ⟨p,g,r⟩ := map_exists n (vInverse n u ((V.const v).rd (V.root M)))
  have a (x) (hx : M.mem x n) :
      M.mem (read M p x) n ∧ read M u (read M p x) = read M v x := by
    rw [r _ hx]
    exact inverse_at h.2.1 (by rw [same]; exact (in_bag _ _ _).mpr ⟨_,hx,rfl⟩)
  refine ⟨p,⟨g,?_,fun x hx => (a x hx).1,?_⟩,fun x hx => (a x hx).2.symm⟩
  · intro x y hx hy e
    exact k.2.1 _ _ hx hy (by rw [← (a x hx).2,← (a y hy).2,e])
  · intro y hy
    have m := (in_bag n u (read M u y)).mpr ⟨_,hy,rfl⟩
    rw [same,in_bag] at m
    obtain ⟨x,hx,e⟩ := m
    exact ⟨_,hx,h.2.1 _ _ (a x hx).1 hy ((a x hx).2.trans e.symm)⟩

def unordered (M : Model.{u}) (Y f n s : M.obj) :=
  cut M (M.power (M.power n)) fun C =>
    ∃ t, Tuple M Y n t ∧ bag M n t = s ∧ C = paint M f n t

theorem vUnordered (Y f : M.obj) (h : V A a) (k : V A b) :
    V A (fun x => unordered M Y f (a x) (b x)) := by
  unfold unordered
  repeat' first | with_reducible apply dTuple | with_reducible apply vBag |
    with_reducible apply vPaint | step311

theorem descent (f : M.obj) (h : Tuple M Y n t) :
    unordered M Y f n (bag M n t) = orbit M n (paint M f n t) := by
  apply M.ext
  intro B
  rw [unordered,mem_cut _ (by repeat' first | with_reducible apply dTuple | with_reducible apply vBag | with_reducible apply vPaint | step311),in_orbit]
  constructor
  · rintro ⟨_,v,k,e,rfl⟩
    obtain ⟨p,P,R⟩ := between h k e.symm
    exact ⟨p,P,equivariant _ P R⟩
  · rintro ⟨p,P,rfl⟩
    obtain ⟨q,a⟩ := h.reorder P
    have e := equivariant f P (u:=t) (v:=act M t n p) (act_spec _ _ _).2
    rw [← e]
    exact ⟨(M.power_spec _ _).mpr (good _ _ _).1,_,q,a,rfl⟩

theorem own_color (f : M.obj) (h : Tuple M Y n t) :
    M.mem (paint M f n t) (unordered M Y f n (bag M n t)) := by
  rw [unordered,mem_cut _ (by repeat' first | with_reducible apply dTuple | with_reducible apply vBag | with_reducible apply vPaint | step311)]
  exact ⟨(M.power_spec _ _).mpr (good _ _ _).1,t,h,rfl,rfl⟩
end IU331
