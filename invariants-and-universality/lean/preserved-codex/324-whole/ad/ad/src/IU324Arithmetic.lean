import IU324Cancel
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

variable {i j n w v t : M.obj} {m k p q d l r : N M}

/-- Binomial coefficients by the model cardinal of the model's set
of k-subsets. The arguments here may themselves be nonstandard. -/
def chooseSet (M : Model.{u}) (a b : M.obj) :=
  cut M (M.power a) (Size M b)
def Choose (M : Model.{u}) (a b r : N M) := Size M r.v (chooseSet M a.v b.v)
def PowTwo (M : Model.{u}) (j p : N M) := Size M p.v (M.power j.v)
def Minus (M : Model.{u}) (m k d : N M) := Size M d.v (diff M m.v k.v)

theorem choose_iff (a b x : M.obj) :
    M.mem x (chooseSet M a b) ↔ M.sub x a ∧ Size M b x := by
  rw [chooseSet,mem_cut _ (dsize (V.const _) (V.root M)),M.power_spec]

theorem choose_congr (e : Size M a b) (h : Size M c t) :
    Size M (chooseSet M a c) (chooseSet M b t) := by
  obtain ⟨f,_,df,rfl⟩ := e
  refine bij (dpush (V.const f) (V.root M)) (fun x y hx hy =>
    push_cancel df ((choose_iff _ _ _).mp hx).1 ((choose_iff _ _ _).mp hy).1) ?_
  intro y
  rw [choose_iff]
  constructor
  · rintro ⟨s,u⟩
    obtain ⟨x,sx,w,rfl⟩ := on_image df s u
    exact ⟨x,(choose_iff _ _ _).mpr ⟨sx,h.trans w⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,u⟩ := (choose_iff _ _ _).mp hx
    exact ⟨push_sub _ s,map_size (h.rev.trans u) (fun _ _ hi hj => df _ _ (s _ hi) (s _ hj))⟩

theorem extra_size (n j : M.obj) : Size M (choices M n j) (extras M n j) := by
  refine bij (v:=fun a => diff M a (singles M j)) (by mobj)
    (fun _ _ hx hy eq => (remove_singles hx).2.symm.trans
      ((congrArg _ eq).trans (remove_singles hy).2)) ?_
  intro y
  constructor
  · exact fun h => ⟨_,(insert_singles h).1,(insert_singles h).2.symm⟩
  · rintro ⟨x,hx,rfl⟩; exact (remove_singles hx).1

theorem extra_choose (sm : Small M j) (le : M.sub j n) :
    extras M n j =
    chooseSet M (diff M (parts M j) (singles M j)) (diff M n j) := by
  apply M.ext
  intro x
  rw [extra_iff,choose_iff]
  exact and_congr_right fun h => union_cancel sm le
    (fun y hy => ((diff_iff _ _ _).mp (h y hy)).2) (size_singles j)

theorem minus_exists (m k : N M) : ∃ d, Minus M m k d :=
  numbered ((nsmall m).down (b:=diff M m.v k.v) fun _ h => ((diff_iff _ _ _).mp h).1)

theorem power_exists (j : N M) : ∃ p, PowTwo M j p := numbered (nsmall j).power

theorem pred_parts (s : PowTwo M k p) (h : Minus M p 1 q) : Size M q.v (parts M k.v) := by
  have sb : M.sub (1 : N M).v (M.power k.v) := by
    intro x hx
    rw [(IU322.Internal.mem_one M _).mp hx]
    exact (M.power_spec _ _).mpr (emsub _)
  have le : (1 : N M) ≤ p := Size.mono (size_id _) s (inclusion sb)
  have e : diff M (M.power k.v) (1 : N M).v = parts M k.v := by
    apply M.ext
    intro x
    rw [diff_iff,parts_iff,M.power_spec]
    exact and_congr_right fun _ => (not_congr (IU322.Internal.mem_one M x)).trans
      ⟨pos_of_ne,by rintro ⟨y,hy⟩ eq; exact M.empty_spec _ (eq ▸ hy)⟩
  rw [← e]
  exact Size.trans h (cancel (nsmall _) (num_sub le) sb s (size_id _))

theorem available (s : PowTwo M k p) (h : Minus M p 1 q) (u : Minus M q k l) :
    Size M l.v (diff M (parts M k.v) (singles M k.v)) := by
  have t := pred_parts s h
  have le : k ≤ q := (size_singles k.v).mono t (inclusion (singles_sub _))
  exact Size.trans u (cancel (nsmall _) (num_sub le) (singles_sub _) t (size_singles _))

theorem term_arithmetic (le : k ≤ m) (s : PowTwo M k p)
    (h : Minus M p 1 q) (u : Minus M q k l) (v : Minus M m k d) :
    Term M m.v k.v r.v ↔ Choose M l d r := by
  unfold Term Choose
  rw [(extra_size m.v k.v).congr,extra_choose (nsmall _) (num_sub le)]
  exact (choose_congr (available s h u).rev (Size.rev v)).congr

/-- Arithmetic rendering of binom(2^j-1-j,n-j). -/
def Coefficient (M : Model.{u}) (m k r : N M) :=
  ∃ p q l d, PowTwo M k p ∧ Minus M p 1 q ∧ Minus M q k l ∧
    Minus M m k d ∧ Choose M l d r

theorem coefficient_iff (le : k ≤ m) :
    Coefficient M m k r ↔ Term M m.v k.v r.v := by
  constructor
  · rintro ⟨_,_,_,_,s,h,u,v,t⟩
    exact (term_arithmetic le s h u v).mpr t
  · intro t
    obtain ⟨p,s⟩ := power_exists k
    obtain ⟨q,h⟩ := minus_exists p 1
    obtain ⟨l,u⟩ := minus_exists q k
    obtain ⟨d,v⟩ := minus_exists m k
    exact ⟨p,q,l,d,s,h,u,v,(term_arithmetic le s h u v).mp t⟩

def Maximum (M : Model.{u}) (m r : N M) :=
  (∀ j : N M, 0 < j → j ≤ m → ∃ b, Coefficient M m j b ∧ b ≤ r) ∧
  ∃ j : N M, 0 < j ∧ j ≤ m ∧ Coefficient M m j r

theorem maximum_iff (m r : N M) : Maximum M m r ↔ Formula M m r := by
  constructor
  · rintro ⟨h,j,pj,lj,cj⟩
    refine ⟨fun i pi li => ?_,j,pj,lj,(coefficient_iff lj).mp cj⟩
    obtain ⟨b,s,l⟩ := h i pi li
    exact (Size.rev ((coefficient_iff li).mp s)).into.comp (inclusion (num_sub l))
  · rintro ⟨h,j,pj,lj,cj⟩
    refine ⟨fun i pi li => ?_,j,pj,lj,(coefficient_iff lj).mpr cj⟩
    obtain ⟨b,s⟩ := numbered (choices_finite m.v i)
    exact ⟨b,(coefficient_iff li).mpr s,emb_le (s.into.comp (h i pi li))⟩

end IU324AD
