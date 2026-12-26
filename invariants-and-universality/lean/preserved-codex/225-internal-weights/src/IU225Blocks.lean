import IU225Rank
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-- Countable lists presented on subsets of the *model's* omega. Row
parameters and lengths are read from two internal tables. -/
structure ListCode (M : Model.{u}) where
  dom : M.obj
  sizes : M.obj
  bases : M.obj
  positive : ∀ p : N M, Has dom p → 0 < val M sizes p

namespace ListCode
variable (A : ListCode M)
def len (p : N M) := val M A.sizes p
def baseAt (p : N M) := view M (read M A.bases p.v)
def Pos (x : N M) := cp (lo x) (hi x) = x ∧ Has A.dom (lo x) ∧ hi x < A.len (lo x)
theorem pos_pair (p i : N M) : A.Pos (cp p i) ↔ Has A.dom p ∧ i < A.len p := by
  simp [Pos]
theorem start {p : N M} (hp : Has A.dom p) : A.Pos (cp p 0) :=
  (A.pos_pair p _).mpr ⟨hp,A.positive _ hp⟩
theorem positions : ∃ s, ∀ x : N M, Has s x ↔ A.Pos x :=
  ⟨_,collect_spec (M:=M) (P:=A.Pos) (by unfold Pos Has len; fd)⟩
end ListCode

variable {A B : ListCode M} {x y z : N M} {f g : Fn M}
def Legal (A B : ListCode M) (p q : N M) := TLe (A.baseAt p) (B.baseAt q)

/-- A function is admitted exactly when its entire table exists in M and
its restriction is a bijection preserving every block. -/
structure Perm (A : ListCode M) (g : Fn M) : Prop where
  coded : Inside g
  maps : ∀ x, A.Pos x → A.Pos (g x)
  same : ∀ x, A.Pos x → lo (g x) = lo x
  inj : ∀ x y, A.Pos x → A.Pos y → g x = g y → x = y
  onto : ∀ y, A.Pos y → ∃ x, A.Pos x ∧ g x = y

theorem swapPerm (hx : A.Pos x) (hy : A.Pos y) (e : lo x = lo y) :
    Perm A (flipAt x y) := by
  refine ⟨graph_exists (by unfold flipAt; fd),fun _ h => flip_closed hx hy h,?_,?_,?_⟩
  · intro i _
    by_cases u : i = x
    · subst i; rw [flip_l,e]
    by_cases v : i = y
    · subst i; rw [flip_r,e]
    simp [flipAt,u,v]
  · intro i j _ _ h
    simpa only [flip_twice] using congrArg (flipAt x y) h
  · exact fun i hi => ⟨_,flip_closed hx hy hi,flip_twice _ _ _⟩

theorem perm_id (A : ListCode M) : Perm A id :=
  ⟨graph_exists (by unfold id; fd),fun _ h => h,fun _ _ => rfl,
    fun _ _ _ _ h => h,fun i h => ⟨i,h,rfl⟩⟩

theorem Perm.comp (u : Perm A f) (v : Perm A g) : Perm A (fun x => f (g x)) := by
  refine ⟨?_,fun x hx => u.maps _ (v.maps x hx),
    fun x hx => (u.same _ (v.maps x hx)).trans (v.same x hx),?_,?_⟩
  · obtain ⟨r,w⟩ := u.coded.repr
    obtain ⟨s,h⟩ := v.coded.repr
    rw [w,h]; apply graph_exists; fd
  · exact fun x y hx hy e => v.inj _ _ hx hy (u.inj _ _ (v.maps x hx) (v.maps y hy) e)
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := u.onto _ hy
    obtain ⟨x,hx,rfl⟩ := v.onto _ ht
    exact ⟨_,hx,rfl⟩

theorem Perm.inverse (u : Perm A g) :
    ∃ f, Perm A f ∧ (∀ x, A.Pos x → f (g x) = x) ∧ (∀ x, A.Pos x → g (f x) = x) := by
  let b := fun y => pick (0 : N M) fun x => A.Pos x ∧ g x = y
  have l (x) (hx : A.Pos x) : b (g x) = x :=
    pick_spec (p:=fun t => A.Pos t ∧ g t = g x) ⟨hx,rfl⟩ fun t h => u.inj _ _ h.1 hx h.2
  have r (x) (hx : A.Pos x) : A.Pos (b x) ∧ g (b x) = x := by
    obtain ⟨i,hi,rfl⟩ := u.onto _ hx
    rw [l i hi]; exact ⟨hi,rfl⟩
  refine ⟨b,⟨?_,fun x h => (r x h).1,?_,?_,fun x h => ⟨_,u.maps _ h,l x h⟩⟩,l,
    fun x h => (r x h).2⟩
  · obtain ⟨s,h⟩ := u.coded.repr
    unfold b; rw [h]; apply graph_exists; apply Num.pick
    unfold ListCode.Pos Has ListCode.len; fd
  · intro x hx
    exact (u.same _ (r x hx).1).symm.trans (congrArg lo (r x hx).2)
  · intro x y hx hy e
    exact (r x hx).2.symm.trans ((congrArg g e).trans (r y hy).2)

/-- The orbit is exactly the internal ordinal of this row, with the row tag. -/
theorem orbit (hx : A.Pos x) :
    (∃ g, Perm A g ∧ g x = y) ↔ A.Pos y ∧ lo x = lo y := by
  constructor
  · rintro ⟨g,h,rfl⟩; exact ⟨h.maps _ hx,(h.same _ hx).symm⟩
  · rintro ⟨hy,h⟩; exact ⟨_,swapPerm hx hy h,flip_l _ _⟩

/-- Closedness tested on one coordinate at a time among coded permutations. -/
theorem closed (u : Inside g) (v : ∀ i j, A.Pos i → A.Pos j → g i = g j → i = j)
    (w : ∀ j, A.Pos j → ∃ i, A.Pos i ∧ g i = j)
    (d : ∀ i, A.Pos i → ∃ f, Perm A f ∧ f i = g i) : Perm A g :=
  ⟨u,fun i h => ((orbit h).mp (d i h)).1,fun i h => ((orbit h).mp (d i h)).2.symm,v,w⟩

/-- Finiteness via a coded injection into an internal natural. -/
def Small (P : N M → Prop) := ∃ n : N M, ∃ t : M.obj,
  (∀ i, P i → val M t i < n) ∧
  ∀ i j, P i → P j → val M t i = val M t j → i = j

theorem row_small {P : N M → Prop} {p : N M}
    (h : ∀ x, P x → A.Pos x ∧ lo x = p) : Small P := by
  obtain ⟨r,e⟩ := code (M:=M) (f:=hi) (by fd)
  refine ⟨A.len p,r,?_,?_⟩
  · intro i u
    rw [e,← (h i u).2]; exact (h i u).1.2.2
  · intro i j u v d
    rw [e] at d
    have l := (h i u).2.trans (h j v).2.symm
    exact (h i u).1.1.symm.trans ((congr (congrArg cp l) d).trans (h j v).1.1)

structure Match (A B : ListCode M) (U d : M.obj) : Prop where
  sub : ∀ x : N M, Has U x → A.Pos x
  stable : ∀ g, Perm A g → ∀ x, Has U x → Has U (g x)
  maps : ∀ x : N M, Has U x → B.Pos (val M d x)
  legal : ∀ x : N M, Has U x → Legal A B (lo x) (lo (val M d x))
  onto : ∀ y, B.Pos y → ∃ x : N M, Has U x ∧ val M d x = y
  finite : ∀ y, B.Pos y → Small (fun x => Has U x ∧ val M d x = y)
  equiv : ∀ g, Perm A g → ∃ h, Perm B h ∧
    ∀ x, Has U x → val M d (g x) = h (val M d x)

/-- Exactly the three independent pieces of a weight certificate. -/
structure Plan (M : Model.{u}) where
  used : M.obj
  route : M.obj
  full : M.obj

namespace Plan
variable (w : Plan M)
def dest (p : N M) := val M w.route p
def Slot (A : ListCode M) (q x : N M) :=
  A.Pos x ∧ Has w.used (lo x) ∧ w.dest (lo x) = q ∧ (Has w.full (lo x) ∨ hi x = 0)
def tokens (A : ListCode M) (q : N M) := collect M (w.Slot A q)
theorem tokens_iff (A : ListCode M) (q x : N M) :
    Has (w.tokens A q) x ↔ w.Slot A q x := by
  apply collect_spec; unfold Slot ListCode.Pos ListCode.len dest Has; fd
theorem tokens_def {Γ : Type u} {C : Ctx M Γ} {i : Γ → N M} (A : ListCode M)
    (h : Num C i) : V C (fun t => w.tokens A (i t)) := by
  unfold tokens collect
  apply V.pick (V.const _)
  unfold Slot ListCode.Pos ListCode.len dest Has
  fd

def weight (A : ListCode M) (p : N M) : N M :=
  if Has w.used p then (if Has w.full p then A.len p else 1) else 0

theorem contribution {p : N M} (hp : Has A.dom p) (q i : N M) :
    Has (w.tokens A q) (cp p i) ↔ w.dest p = q ∧ i < w.weight A p := by
  rw [tokens_iff,Slot,A.pos_pair,lo_cp,hi_cp]
  unfold weight
  have one : i < 1 ↔ i = 0 := ltS.trans ⟨fun t => anti t (zle _),fun h => .inl h⟩
  by_cases l : Has w.used p
  · by_cases r : Has w.full p
    · simp [hp,l,r,and_comm]
    · simp only [hp,l,r,ite_true,ite_false,one,true_and,false_or]
      exact ⟨fun t => t.2,fun t => ⟨t.2.symm ▸ A.positive p hp,t⟩⟩
  · simp [l,lt0]
end Plan

structure Weights (A B : ListCode M) (w : Plan M) : Prop where
  assigned : ∀ p : N M, Has w.used p →
    Has A.dom p ∧ Has B.dom (w.dest p) ∧ Legal A B p (w.dest p)
  totals : ∀ q : N M, Has B.dom q → Count (w.tokens A q) (B.len q)

end IU225
