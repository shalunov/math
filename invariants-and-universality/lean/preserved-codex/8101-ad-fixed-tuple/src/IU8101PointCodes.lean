import IU8101Quotient

/-! Real codes built from the metric presentation, without a chart or any
choice of representatives. All scales, centres and codes belong to M. -/
open IU16410 IU823FO
open IU641.FO (pick_set)
noncomputable section
namespace IU8101.FO
universe u
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

/-- The dyadic strict comparisons of the metric. A triple is
(n,(x,y)) for distance less than 2^(-n). -/
def Close (M : Model.{u}) (d : M.obj) (n : N M) (x y : M.obj) :=
  M.atPair d n.v (M.ordered x y)

/-- The portion of a separable metric presentation used below. Each
coordinate allows its own carrier, comparison set and dense sequence.
No completeness, Borel hypotheses or countability of classes are needed
for the representative array. -/
def DenseMetric (M : Model.{u}) (Y d c : M.obj) :=
  On M M.omega c ∧
  (∀ j : N M, M.mem (read M c j.v) Y) ∧
  (∀ x, M.mem x Y → ∀ n : N M, ∃ j : N M, Close M d n x (read M c j.v)) ∧
  (∀ x y, M.mem x Y → M.mem y Y → (∀ n : N M, Close M d n x y) → x = y) ∧
  (∀ n : N M, ∀ x y z, M.mem x Y → M.mem y Y → M.mem z Y →
    Close M d (S n) x z → Close M d (S n) y z → Close M d n x y)

def Presented (M : Model.{u}) (X Dm C : M.obj) :=
  On M M.omega Dm ∧ On M M.omega C ∧
  ∀ i, M.mem i M.omega → DenseMetric M (read M X i) (read M Dm i) (read M C i)

def code (M : Model.{u}) (d c x : M.obj) :=
  pick M.empty fun r => ∀ k, M.mem k r ↔ M.mem k M.omega ∧
    Close M d (lo (asN M k)) x (read M c (hi (asN M k)).v)

theorem codeV {d c x : Γ → M.obj} (hd : V A d) (hc : V A c) (hx : V A x) :
    V A (fun a => code M (d a) (c a) (x a)) := by
  unfold code Close Sets.atPair
  apply V.pick (V.const _)
  fd

theorem mem_code (M : Model.{u}) (d c x k : M.obj) :
    M.mem k (code M d c x) ↔ M.mem k M.omega ∧
      Close M d (lo (asN M k)) x (read M c (hi (asN M k)).v) := by
  apply pick_set
  apply sep
  unfold Close Sets.atPair
  fd

theorem code_real (M : Model.{u}) (d c x : M.obj) :
    M.sub (code M d c x) M.omega :=
  fun k hk => ((mem_code M d c x k).mp hk).1

theorem code_bit (M : Model.{u}) (d c x : M.obj) (n j : N M) :
    M.mem (cp n j).v (code M d c x) ↔ Close M d n x (read M c j.v) := by
  rw [mem_code,and_iff_right (cp n j).ok,asN_v,lo_cp,hi_cp]

theorem code_injective {Y d c x y : M.obj} (a : DenseMetric M Y d c)
    (hx : M.mem x Y) (hy : M.mem y Y) (e : code M d c x = code M d c y) : x = y := by
  obtain ⟨_,centres,dense,sepY,triangle⟩ := a
  apply sepY x y hx hy
  intro n
  obtain ⟨j,hj⟩ := dense x hx (S n)
  have b := (code_bit M d c x (S n) j).mpr hj
  rw [e] at b
  exact triangle n x y _ hx hy (centres j) hj ((code_bit _ _ _ _ _ _).mp b)

/-- The graph of the injection is itself an internal set. -/
theorem internal_code_graph {Y d c : M.obj} (a : DenseMetric M Y d c) :
    ∃ F, On M Y F ∧ (∀ x, M.mem x Y → M.mem (read M F x) (M.power M.omega)) ∧
      (∀ x y, M.mem x Y → M.mem y Y → read M F x = read M F y → x = y) ∧
      ∀ x, M.mem x Y → ∀ n j : N M,
        (M.mem (cp n j).v (read M F x) ↔ Close M d n x (read M c j.v)) := by
  have k := tab_spec Y (codeV (V.const d) (V.const c) (V.root M))
  refine ⟨_,k.1,fun x hx => ?_,fun x y hx hy e => ?_,fun x hx n j => ?_⟩
  · rw [k.2 x hx,M.power_spec]
    exact code_real _ _ _ _
  · rw [k.2 x hx,k.2 y hy] at e
    exact code_injective a hx hy e
  · rw [k.2 x hx,code_bit]

end IU8101.FO
