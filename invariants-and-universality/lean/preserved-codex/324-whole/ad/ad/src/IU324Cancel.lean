import IU324Sharp
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {B C d p q i j k n : M.obj}

theorem Size.trans (s : Size M a b) (t : Size M b c) : Size M a c := by
  obtain ⟨f,_,di,rfl⟩ := t
  exact map_size s di

theorem Size.congr (h : Size M a b) : Size M n a ↔ Size M n b :=
  ⟨fun t => t.trans h,fun t => t.trans h.rev⟩

theorem bij {v : M.obj → M.obj} (d : V (base M) v)
    (u : ∀ x y, M.mem x a → M.mem y a → v x = v y → x = y)
    (on : ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ y = v x) : Size M a b := by
  have e : img M a v = b := M.ext _ _ fun y => (mem_img _ d _).trans (on y).symm
  exact e ▸ number_image (size_id a) d u

def swap (M : Model.{u}) (x y z : M.obj) := if z = x then y else if z = y then x else z

theorem swap_swap (x y z : M.obj) : swap M x y (swap M x y z) = z := by
  by_cases h : x = y
  · subst y
    by_cases hz : z = x <;> simp [swap,hz]
  by_cases hx : z = x
  · subst z; simp [swap,Ne.symm h]
  by_cases hy : z = y
  · subst z; simp [swap]
  simp [swap,hx,hy]

theorem swap_mem (s : M.mem x a) (t : M.mem y a) (h : M.mem z a) :
    M.mem (swap M x y z) a := by unfold swap; split <;> first | assumption | split <;> assumption

/-- Extend a preassigned bijection on the smaller subsets by swapping
two arguments at each step of internal finite-set induction. -/
theorem straighten (s : Small M a) (sa : M.sub a B) (t : Size M B C)
    (di : Distinct M a g) (sb : M.sub (push M g a) C) :
    ∃ f, Distinct M B f ∧ push M f B = C ∧ ∀ x, M.mem x a → read M f x = read M g x := by
  apply inductionSet (p:=fun d => ∃ f, Distinct M B f ∧ push M f B = C ∧
    ∀ x, M.mem x d → read M f x = read M g x) _ s _ _
  · unfold Distinct push; ob
  · obtain ⟨f,_,df,e⟩ := t
    exact ⟨f,df,e,fun _ h => (M.empty_spec _ h).elim⟩
  intro d x sd hx ih
  obtain ⟨f,df,e,ok⟩ := ih
  have h := sb _ (pushed g hx)
  rw [← e] at h
  obtain ⟨y,hy,eq⟩ := (push_iff _ _ _).mp h
  have bx := sa _ hx
  obtain ⟨k,_,ev⟩ := IU311Internal.map_exists B
    (f:=fun z => read M f (swap M x y z)) (by unfold swap; ob)
  refine ⟨k,fun u v hu hv et => ?_,?_,fun z hz => ?_⟩
  · rw [ev _ hu,ev _ hv] at et
    have u' := df _ _ (swap_mem bx hy hu) (swap_mem bx hy hv) et
    exact (swap_swap x y u).symm.trans ((congrArg _ u').trans (swap_swap x y v))
  · rw [← e]
    apply M.ext
    intro z
    rw [push_iff,push_iff]
    constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,swap_mem bx hy hu,ev _ hu⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨_,swap_mem bx hy hu,?_⟩
      rw [ev _ (swap_mem bx hy hu),swap_swap]
  · by_cases ex : z = x
    · subst z; rw [ev x bx,swap,ite_eq_left rfl,eq]
    have hd := ((mem_add _ _ _).mp hz).resolve_right ex
    have ey : z ≠ y := fun hzy => ex (di z x (sd _ hd) hx
      ((ok z hd).symm.trans ((congrArg _ hzy).trans eq.symm)))
    rw [ev z (sa z (sd z hd)),swap,ite_eq_right ex,ite_eq_right ey,ok _ hd]

theorem cancel (s : Small M a) (sa : M.sub a B) (sb : M.sub b C)
    (h : Size M B C) (e : Size M a b) : Size M (diff M B a) (diff M C b) := by
  obtain ⟨g,_,di,rfl⟩ := e
  obtain ⟨f,df,rfl,ok⟩ := straighten s sa h di sb
  refine bij ((V.const f).rd (V.root M)) (fun _ _ hx hy =>
    df _ _ ((diff_iff _ _ _).mp hx).1 ((diff_iff _ _ _).mp hy).1) ?_
  intro y
  rw [diff_iff]
  constructor
  · rintro ⟨hy,no⟩
    obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp hy
    exact ⟨x,(diff_iff _ _ _).mpr ⟨hx,fun t =>
      no ((push_iff _ _ _).mpr ⟨x,t,ok x t⟩)⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨t,no⟩ := (diff_iff _ _ _).mp hx
    refine ⟨pushed f t,fun he => ?_⟩
    obtain ⟨z,hz,k⟩ := (push_iff _ _ _).mp he
    exact no ((df _ _ t (sa _ hz) (k.trans (ok z hz).symm)).symm ▸ hz)

theorem glue (sa : M.sub a B) (sb : M.sub b C)
    (e : Size M a b) (h : Size M (diff M B a) (diff M C b)) : Size M B C := by
  obtain ⟨f,_,df,ef⟩ := e
  obtain ⟨g,_,dg,eg⟩ := h
  let v := fun x => if M.mem x a then read M f x else read M g x
  have left (x) (hx : M.mem x a) : M.mem (read M f x) b := ef ▸ pushed f hx
  have right (x) (hx : M.mem x (diff M B a)) : M.mem (read M g x) C ∧ ¬ M.mem (read M g x) b :=
    (diff_iff _ _ _).mp (eg ▸ pushed g hx)
  refine bij (v:=v) (by unfold v; ob) (fun x y hx hy eq => ?_) (fun y => ?_)
  · unfold v at eq
    split at eq <;> rename_i l <;> split at eq <;> rename_i r
    · exact df _ _ l r eq
    · exact ((right _ ((diff_iff _ _ _).mpr ⟨hy,r⟩)).2 (eq ▸ left _ l)).elim
    · exact ((right _ ((diff_iff _ _ _).mpr ⟨hx,l⟩)).2 (eq.symm ▸ left _ r)).elim
    · exact dg _ _ ((diff_iff _ _ _).mpr ⟨hx,l⟩) ((diff_iff _ _ _).mpr ⟨hy,r⟩) eq
  constructor
  · intro hy
    by_cases u : M.mem y b
    · rw [← ef] at u
      obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp u
      exact ⟨_,sa _ hx,(ite_eq_left hx).symm⟩
    · have k := (diff_iff C b y).mpr ⟨hy,u⟩
      rw [← eg] at k
      obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp k
      obtain ⟨t,p⟩ := (diff_iff _ _ _).mp hx
      exact ⟨x,t,(ite_eq_right p).symm⟩
  · rintro ⟨x,hx,rfl⟩
    unfold v
    split
    next t => exact sb _ (left _ t)
    next t => exact (right _ ((diff_iff _ _ _).mpr ⟨hx,t⟩)).1

theorem union_cancel (s : Small M a) (sa : M.sub a B)
    (disj : ∀ x, M.mem x d → ¬ M.mem x b) (e : Size M a b) :
    Size M B (un M b d) ↔ Size M (diff M B a) d := by
  have sb : M.sub b (un M b d) := fun _ hx => (mem_un _ _ _).mpr (.inl hx)
  have eq : diff M (un M b d) b = d := by
    apply M.ext
    intro x
    rw [diff_iff,mem_un]
    exact ⟨fun p => p.1.resolve_left p.2,fun h => ⟨.inr h,disj _ h⟩⟩
  exact ⟨fun t => eq ▸ cancel s sa sb t e,fun h => glue sa sb e (by rwa [eq])⟩

end IU324AD
