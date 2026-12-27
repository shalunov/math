import IU881Permute
/-! Project an open cover along a partial matching. A target word is
admitted when *every* compatible source word is seen by this level. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}

def same (n : N M) (x y : M.obj) :=
  ∀ i, i < n → (M.mem i.v x ↔ M.mem i.v y)

theorem same.rev (h : same n X Y) : same n Y X :=
  fun _ hi => (h _ hi).symm

theorem same.chain (h : same n X Y) (g : same n Y w) : same n X w :=
  fun _ hi => (h _ hi).trans (g _ hi)

theorem same.mono (h : same n X Y) (le : m ≤ n) : same m X Y :=
  fun _ hi => h _ (tll hi le)

theorem word_eq (h : same n X Y) (x : M.sub X n.v) (y : M.sub Y n.v) : X = Y := by
  apply M.ext; intro z; constructor
  · intro a
    obtain ⟨i,rfl,u⟩ := Slots.nat_covered x a
    exact (h i u).mp a
  · intro a
    obtain ⟨i,rfl,u⟩ := Slots.nat_covered y a
    exact (h i u).mpr a

def pre (n : N M) (x : M.obj) := cut M n.v fun i => M.mem i x

theorem pre_ext (n : N M) (x : M.obj) : extendsWord M x (pre n x) n := by
  have e (i) : M.mem i (pre n x) ↔ M.mem i n.v ∧ M.mem i x := mem_cut _ (by fo) _
  exact ⟨fun _ h => ((e _).mp h).1,fun i h => by rw [e,and_iff_right h]⟩

theorem pre_same (n : N M) (x : M.obj) : same n (pre n x) x :=
  fun _ hi => ((pre_ext n x).2 _ hi).symm

theorem same.carry (h : same n X Y) (u : hit M O X n) : hit M O Y n := by
  obtain ⟨s,a,b,c⟩ := u
  refine ⟨s,a,b,fun i hi => ?_⟩
  let j : N M := ⟨i, Slots.nat_sub n _ hi⟩
  exact (h j hi).symm.trans (c i hi)

def fit (R x y : M.obj) (n : N M) :=
  ∀ i j, i < n → j < n → edge R i j → (M.mem i.v x ↔ M.mem j.v y)

def projected (M : Model.{u}) (R O : M.obj) :=
  cut M (cross M M.omega (M.power M.omega)) fun t =>
    ∃ (n : N M) (w : M.obj), t = M.ordered n.v w ∧
      ∀ u, M.sub u n.v → fit R u w n → seen M O u n

theorem projected_mem (R O : M.obj) (hw : M.sub w n.v) :
    M.mem (M.ordered n.v w) (projected M R O) ↔
      ∀ u, M.sub u n.v → fit R u w n → seen M O u n := by
  unfold projected
  rw [mem_cut _ (by unfold fit edge; repeat' first | with_reducible apply seenD | fs881)]
  constructor
  · rintro ⟨_,i,v,e,h⟩
    obtain ⟨a,rfl⟩ := op_inj (M:=M) e
    obtain rfl := N.ext a
    exact h
  · intro h
    exact ⟨in_cross n.ok ((M.power_spec _ _).mpr (fun _ hx => Slots.nat_sub _ _ (hw _ hx))),
      n,w,rfl,h⟩

def turn (P : M.obj) (n : N M) (w : M.obj) :=
  cut M n.v fun t => M.mem (val M P (asN M t)).v w

theorem turn_sub (P : M.obj) (n : N M) (w : M.obj) : M.sub (turn P n w) n.v := by
  intro t h
  unfold turn at h
  rw [mem_cut _ (by fd)] at h
  exact h.1

theorem turn_bit (P w : M.obj) (h : m < n) :
    M.mem m.v (turn P n w) ↔ M.mem (val M P m).v w := by
  unfold turn
  rw [mem_cut _ (by fd),asN_v,and_iff_right (show M.mem m.v n.v from h)]

theorem turn_inj (p : perm P n) (x : M.sub X n.v) (y : M.sub Y n.v)
    (e : turn P n X = turn P n Y) : X = Y := by
  refine word_eq (fun j hj => ?_) x y
  obtain ⟨i,hi,rfl⟩ := p.2.2 j hj
  rw [← turn_bit P _ hi,← turn_bit P Y hi,e]

theorem turn_seen (a : agrees R P n n) (h : seen M (projected M R O) w n) :
    seen M O (turn P n w) n := by
  obtain ⟨_,m,le,s,hs,sub,agree⟩ := h
  have p := pre_ext m (turn P n w)
  have g : fit R (pre m (turn P n w)) s m := by
    intro i j hi hj e
    rw [← p.2 _ hi,turn_bit _ _ (tll hi le),a i j (tll hi le) (tll hj le) e]
    exact agree _ hj
  obtain ⟨_,l,hl,u⟩ := (projected_mem R O sub).mp hs _ p.1 g
  exact ⟨turn_sub _ _ _,l,ll hl le,((pre_same _ _).mono hl).carry u⟩

theorem projected_budget (r : partialBij M R) (o : budget M O k) :
    budget M (projected M R O) k := by
  intro m
  let n := plus k m
  obtain ⟨P,p,a⟩ := perm_exists r n
  obtain ⟨f,h,i⟩ := o m
  let g := fun w => read M f (turn P n w)
  have d : V (base M) g := by unfold g turn; sets881
  let F := graphOn M (M.power n.v) g
  have e (w) (hw : seen M (projected M R O) w n) : read M F w = g w :=
    rd_graph d ((M.power_spec _ _).mpr hw.1)
  refine ⟨F,fun w hw => ?_,fun w t hw ht eq => ?_⟩
  · rw [e _ hw]; exact h _ (turn_seen a hw)
  · rw [e _ hw,e _ ht] at eq
    exact turn_inj p hw.1 ht.1 (i _ _ (turn_seen a hw) (turn_seen a ht) eq)
end IU881.Shift
