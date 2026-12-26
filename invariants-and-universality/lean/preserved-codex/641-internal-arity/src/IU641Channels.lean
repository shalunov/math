import IU641Intersection
import IU641Binary
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


theorem cp_onto (z : N M) : ∃ a b, cp a b = z := by
  obtain ⟨n,h,l⟩ := first_exists (p:=fun n => z < tri (S n)) (by fd)
    ⟨z,tll (next _) (leT _)⟩
  have e : tri n ≤ z := by
    rcases casesN n with rfl|⟨i,rfl⟩
    · rw [t0]; exact zle _
    exact (total _ _).elim id fun b => (l i (next _) b).elim
  rw [ts] at h
  rcases split_sum _ _ _ h with r|⟨m,b,v⟩
  · exact (nlt e r).elim
  rcases split_sum m (S n) n (tll (next _) (leQ _ _)) with r|⟨k,_,a⟩
  · exact (nlt (ltS.mp b) r).elim
  exact ⟨k,m,by rw [cp,comm k m,← a,v]⟩

theorem cut_add (a b : N M) : cut (plus a b) a = b := by
  apply D.ind (r:=fun a => cut (plus a b) a = b) _ _ _ a
  · repeat' first | with_reducible apply Num.cut | fo2
  · rw [zp,cut0]
  · intro i h; rw [sp,cutss,h]

/-- The primary arm uses even channels for all rows. The second
arm reuses the head and takes the odd channels in order thereafter. -/
def slot (k t i : N M) :=
  if t = 0 ∨ i < k then ev i else S (ev (cut i k))

def channel (M : Model.{u}) (z : M.obj) (a : N M) :=
  pick M.empty fun r => ∀ y, M.mem y r ↔ M.mem y M.omega ∧ M.mem (cp a (asN M y)).v z

def arm (M : Model.{u}) (k t : N M) (z : M.obj) :=
  pick M.empty (IsSeq fun i => channel M z (slot k t i))

theorem channelV {z : Γ → M.obj} {a : Γ → N M} (hz : V A z) (ha : Num A a) :
    V A (fun b => channel M (z b) (a b)) := by
  unfold channel
  apply V.pick (V.const _)
  fd

theorem armV {z : Γ → M.obj} {k t : Γ → N M} (hk : Num A k) (ht : Num A t) (hz : V A z) :
    V A (fun b => arm M (k b) (t b) (z b)) := by
  unfold arm
  apply V.pick (V.const _)
  unfold IsSeq slot ev
  repeat' first | with_reducible apply channelV | with_reducible apply Num.cut | fo2

theorem channel_mem (M : Model.{u}) (z : M.obj) (a : N M) (y : M.obj) :
    M.mem y (channel M z a) ↔ M.mem y M.omega ∧ M.mem (cp a (asN M y)).v z := by
  apply pick_set
  apply sep
  fd

theorem armSeq (M : Model.{u}) (k t : N M) (z : M.obj) :
    IsSeq (fun i => channel M z (slot k t i)) (arm M k t z) := by
  apply pick_set
  apply seq_exists
  unfold slot ev
  repeat' first | with_reducible apply channelV | with_reducible apply Num.cut | fo2

theorem arm_grid (M : Model.{u}) (k t : N M) (z : M.obj) :
    M.mem (arm M k t z) (grid M) := by
  have h := armSeq M k t z
  apply (space_spec _ _ _).mpr
  refine ⟨fun y => (h y).trans (by simp only [seq_read h]),?_⟩
  intro i
  rw [seq_read h]
  exact (M.power_spec _ _).mpr fun _ e => ((channel_mem _ _ _ _).mp e).1

theorem arm_bit (M : Model.{u}) (k t : N M) (z : M.obj) (i j : N M) :
    digit M (arm M k t z) i j ↔ M.mem (cp (slot k t i) j).v z := by
  rw [digit,seq_read (armSeq _ _ _ _),channel_mem,and_iff_right j.ok,asN_v]

theorem arm_shared (M : Model.{u}) (k : N M) (z : M.obj) :
    Shared M k (arm M k 0 z) (arm M k 1 z) := by
  refine ⟨arm_grid _ _ _ _,arm_grid _ _ _ _,?_⟩
  intro j hj
  rw [seq_read (armSeq _ _ _ _),seq_read (armSeq _ _ _ _)]
  simp only [slot,hj,or_true,ite_true]

theorem arm_eq {x y : M.obj} (h : E0 M x y) (k t : N M) :
    cls3 M (arm M k t x) = cls3 M (arm M k t y) := by
  obtain ⟨d,e⟩ := h
  apply (cls3_eq (arm_grid _ _ _ _)).mpr
  intro i
  refine ⟨d,?_⟩
  intro j l
  exact (arm_bit _ _ _ _ _ _).trans ((e _ (ll l (cpR _ _))).trans (arm_bit _ _ _ _ _ _).symm)

theorem arm_inj {x y : M.obj} (k : N M) (hx : M.mem x (cantor M)) (hy : M.mem y (cantor M))
    (a : arm M k 0 x = arm M k 0 y) (b : arm M k 1 x = arm M k 1 y) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,hz⟩ := real_disagreement hx hy ne
  obtain ⟨i,j,rfl⟩ := cp_onto z
  have s : ∃ t r, arm M k t x = arm M k t y ∧ slot k t r = i := by
    obtain ⟨n,rfl|rfl⟩ := parity i
    · exact ⟨0,n,a,by rw [slot,ite_eq_left (Or.inl rfl)]⟩
    · exact ⟨1,plus k n,b,by rw [slot,ite_eq_right (fun h => h.elim (sn _) (nlt (leP _ _))),cut_add]⟩
  obtain ⟨t,r,h,e⟩ := s
  apply hz
  rw [← e,← arm_bit,← arm_bit,h]

end IU641.FO
