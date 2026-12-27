import CEOrders311
import IU311InternalFiniteRelabel
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {D r w v e : M.obj} {n : N M}

theorem valid_r (H : IU311Internal.FiniteRoster M D n r) (h : M.mem x n.v) :
    M.mem (read M r x) D := (H.range _).mpr ⟨_,h,rfl⟩
theorem arrange (H : IU311Internal.FiniteRoster M D n r) (p : Tuple M D w) :
    Tuple M n.v (relabel M n.v r w) := by
  refine ⟨graph_canon _ (by pf),?_⟩
  intro i hi; rw [relabel_at _ _ hi]; exact p.2 _ (valid_r H hi)
theorem arrange_inj (H : IU311Internal.FiniteRoster M D n r) (d : Distinct M D w) :
    Distinct M n.v (relabel M n.v r w) := by
  intro i j hi hj g
  rw [relabel_at _ _ hi,relabel_at _ _ hj] at g
  exact H.inj _ _ hi hj (d _ _ (valid_r H hi) (valid_r H hj) g)

theorem arrange_sub (H : IU311Internal.FiniteRoster M D n r) (h : M.sub (shape M D w) (shape M D v)) :
    M.sub (shape M n.v (relabel M n.v r w)) (shape M n.v (relabel M n.v r v)) := by
  intro a ha
  rw [shape_iff] at ha ⊢
  rcases ha with e|⟨d,s,t,E⟩
  · exact .inl e
  have g := h _ ((shape_iff _ _ _).mpr (.inr ⟨d,s,t,trc_at _ _ _⟩))
  have bit (i) (hi : M.mem i n.v) : M.mem i a ↔ M.mem (read M r i) (trc M D w d) := by
    rw [E,trc_at,relabel_at _ _ hi,and_iff_right hi,and_iff_right (valid_r H hi)]
  rcases (shape_iff _ _ _).mp g with u|⟨f,s',t',E'⟩
  · left; apply subeq _ (emsub _)
    intro i u'
    have h := (bit i ((E _).mp u').1).mp u'
    rw [u] at h; exact (M.empty_spec _ h).elim
  right; refine ⟨_,s',t',?_⟩
  intro i
  by_cases hi : M.mem i n.v
  · rw [bit i hi,E',relabel_at _ _ hi,and_iff_right hi,and_iff_right (valid_r H hi)]
  exact iff_of_false (fun h => hi ((E _).mp h).1) (fun h => hi h.1)
theorem arrange_shape (H : IU311Internal.FiniteRoster M D n r) (h : shape M D w = shape M D v) :
    shape M n.v (relabel M n.v r w) = shape M n.v (relabel M n.v r v) :=
  subeq (arrange_sub H (by rw [h]; exact subrefl _)) (arrange_sub H (by rw [h]; exact subrefl _))

def restore (D r : M.obj) (n : N M) := graph M D (IU311Internal.rosterIndex M n r)
theorem rinv (n : N M) (r : M.obj) : V (base M) (IU311Internal.rosterIndex M n r) := by
  unfold IU311Internal.rosterIndex; apply V.pick <;> pf
theorem restore_at (H : IU311Internal.FiniteRoster M D n r) (hx : M.mem x D) :
    M.mem (read M (restore D r n) x) n.v ∧ read M r (read M (restore D r n) x) = x := by
  rw [restore,read_graph (rinv _ _) hx]
  exact IU311Internal.rosterIndex_exact H hx

theorem restore_mem (H : IU311Internal.FiniteRoster M D n r) : M.mem (restore D r n) (M.power (prod M D n.v)) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (on_graph _ (rinv n r) _).mp hz
  exact (at_prod _ _ _ _).mpr ⟨hi,(restore_at H hi).1⟩

theorem restored (H : IU311Internal.FiniteRoster M D n r) (e w : M.obj) :
    relabel M D (restore D r n) (liftTuple M e n.v (relabel M n.v r w)) = liftTuple M e D w := by
  apply graph_congr _ (by pf) (by pf)
  intro x hx
  obtain ⟨a,b⟩ := restore_at H hx
  rw [lift_read _ _ _ a,relabel_at _ _ a,b]

theorem true_bit (H : IU311Internal.FiniteRoster M D n r) (c e w : M.obj) :
    M.mem (restore D r n) (mask M n.v D c (liftTuple M e n.v (relabel M n.v r w))) ↔
      read M c (liftTuple M e D w) = M.one := by
  rw [mask_mem,restored H,and_iff_right (restore_mem H)]
  exact and_iff_right (fun _ h => (restore_at H h).1)

theorem decode (P : Copy M e) (s : Small M D)
    (b : ∀ t, Tuple M D t → read M c t = M.empty ∨ read M c t = M.one)
    (h : ∀ n, Stable e D c n)
    (p : Tuple M D w) (q : Tuple M D v) (d : Distinct M D w) (g : Distinct M D v)
    (a : shape M D w = shape M D v) :
    read M c (liftTuple M (pre e 0) D w) = read M c (liftTuple M (pre e 0) D v) := by
  obtain ⟨n,r,H⟩ := IU311Internal.finite_roster ((small_iff _).mpr s)
  have m := fixed_mask P s (h n) (arrange H p) (arrange H q) (arrange_inj H d)
    (arrange_inj H g) (arrange_shape H a)
  have bit : read M c (liftTuple M (pre e 0) D w) = M.one ↔
      read M c (liftTuple M (pre e 0) D v) = M.one := by
    rw [← true_bit H,← true_bit H,m]
  have K := pre_copy P 0
  rcases b _ (lift_full K.maps _ _ p).1 with t|t
  · rcases b _ (lift_full K.maps _ _ q).1 with u|u
    · exact t.trans u.symm
    exact (one_ne M ((bit.mpr u).symm.trans t)).elim
  exact t.trans (bit.mp t).symm

/-- Every finite domain can be relabeled after a single copy has been
obtained. No well-ordered choice of rosters, even finite ones, is used. -/
theorem ordinal_adapter (up : IU311Internal.Ordinal311 M) : OrdinalProjection M := by
  intro I r d c W B
  obtain ⟨e,P,h⟩ := simultaneous up W d c
  refine ⟨pre e 0,pre_copy P 0,?_⟩
  intro i hi _ D w v p q f g a
  exact decode P (B _ hi).1 (B _ hi).2 (h _ hi) p q f g a

end CE321.Bridge
