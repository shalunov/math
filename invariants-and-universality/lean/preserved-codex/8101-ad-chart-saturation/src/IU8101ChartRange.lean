import IU8101Borel

/-! Borel image and inverse on the same real codes. The test works on
any of the internal charts, including reindexed bit streams. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {C : Chart M}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5600

def DefMap (M : Model.{u}) (f : M.obj → M.obj) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {z : Γ → M.obj}, V A z → V A (fun a => f (z a))

structure Stream (C : Chart M) (f : M.obj → M.obj) : Prop where
  defn : DefMap M f
  sub : ∀ x, M.sub (f (C.addr x)) M.omega
  bits : ∀ i : N M, Test C (fun z => M.mem i.v (f z))

theorem identity_stream (M : Model.{u}) : Stream (reals M) id :=
  ⟨fun h => h,fun x => x.sub,real_bit⟩

variable {f : M.obj → M.obj} {Y d c R : M.obj}

theorem chosen_test (s : Stream C f) (n j : N M) :
    Test C (fun z => Chosen M (f z) n j) := by
  unfold Chosen Machine.Smallest
  apply Test.and (s.bits _)
  apply test_all
  · intro Γ A i z h k
    exact (h.lt (Num.const j)).imp (((Num.const n).cp h).v.mem (s.defn k)).neg
  exact fun i => (test_const C (i < j)).imp (s.bits _).neg

theorem hit_test (s : Stream C f) :
    Test C (fun z => HasHit M (f z)) := by
  unfold HasHit
  apply test_all
  · intro Γ A i z h k
    apply D.exN
    exact (h.up.cp (Num.norm (V.last _))).v.mem (s.defn k.up)
  intro i
  exact test_ex (fun n v => ((Num.const i).cp n).v.mem (s.defn v)) (fun j => s.bits _)

theorem near_test (s : Stream C f) (d c : M.obj) :
    Test C (fun z => NearTest M d c (f z)) := by
  unfold NearTest
  repeat' first
    | with_reducible apply chosen_test s
    | with_reducible apply test_const
    | with_reducible apply Test.imp
    | with_reducible apply Test.and
    | with_reducible apply test_all
    | with_reducible apply test_ex
    | intro Γ A i z h k
      have hk : V A (fun a => f (z a)) := s.defn k
      simp only [Chosen, Machine.Smallest, Close, Sets.atPair]
      repeat' first | fo2 | exact hk | exact hk.up | exact hk.up.up | exact hk.up.up.up | exact hk.up.up.up.up | exact hk.up.up.up.up.up | exact hk.up.up.up.up.up.up
    | intro

theorem margin_test (s : Stream C f) (R c : M.obj) (n j : N M) :
    Test C (fun z => MarginTest M R c (f z) n j) := by
  unfold MarginTest
  repeat' first
    | with_reducible apply chosen_test s
    | with_reducible apply test_const
    | with_reducible apply Test.imp
    | with_reducible apply Test.and
    | with_reducible apply test_all
    | with_reducible apply test_ex
    | intro Γ A i z h k
      have hk : V A (fun a => f (z a)) := s.defn k
      simp only [Chosen, Machine.Smallest, Below, Sets.atPair]
      repeat' first | with_reducible apply scaleN | fo2 | exact hk | exact hk.up | exact hk.up.up | exact hk.up.up.up | exact hk.up.up.up.up | exact hk.up.up.up.up.up | exact hk.up.up.up.up.up.up
    | intro

theorem range_test (s : Stream C f) (d c R : M.obj) :
    Test C (fun z => RangeTest M d c R (f z)) := by
  refine (hit_test s).and ((near_test s d c).and ?_)
  apply test_all
  · intro Γ A i z h k
    have hk : V A (fun a => f (z a)) := s.defn k
    unfold MarginTest Chosen Machine.Smallest Below Sets.atPair
    repeat' first | with_reducible apply scaleN | fo2 | exact hk | exact hk.up | exact hk.up.up | exact hk.up.up.up | exact hk.up.up.up.up | exact hk.up.up.up.up.up | exact hk.up.up.up.up.up.up
  exact fun i => (s.bits i).iff (margin_test s R c _ _)

theorem image_borel (p : Polish M Y d c R) :
    (reals M).Borel (fun r => ∃ x, M.mem x Y ∧ r.v = code M d c x) := by
  have e : (fun r : Real M => ∃ x, M.mem x Y ∧ r.v = code M d c x) =
      (fun r : Real M => RangeTest M d c R r.v) :=
    funext fun r => propext (range_iff p r).symm
  apply Eq.mpr (congrArg (reals M).Borel e)
  exact (range_test (identity_stream M) d c R).borel

def point (M : Model.{u}) (Y d c r : M.obj) :=
  pick M.empty (fun x => M.mem x Y ∧ r = code M d c x)

theorem pointV {Γ : Type u} {A : Ctx M Γ} {Y d c r : Γ → M.obj}
    (a : V A Y) (b : V A d) (g : V A c) (h : V A r) :
    V A (fun t => point M (Y t) (d t) (c t) (r t)) := by
  unfold point
  apply V.pick (V.const _)
  repeat' first | with_reducible apply codeV | fo1

theorem point_code (p : Polish M Y d c R) {x : M.obj} (hx : M.mem x Y) :
    point M Y d c (code M d c x) = x := by
  unfold point
  exact pick_spec (p:=fun y => M.mem y Y ∧ code M d c x = code M d c y)
    ⟨hx,rfl⟩ (fun _ h => code_injective p.dense h.1 hx h.2.symm)

theorem point_spec (p : Polish M Y d c R) {r : M.obj} (sr : M.sub r M.omega)
    (h : RangeTest M d c R r) :
    M.mem (point M Y d c r) Y ∧ r = code M d c (point M Y d c r) := by
  obtain ⟨x,hx,e⟩ := (range_iff p ⟨r,sr⟩).mp h
  change r = code M d c x at e
  rw [e,point_code p hx]
  exact ⟨hx,rfl⟩

end IU8101.FO
