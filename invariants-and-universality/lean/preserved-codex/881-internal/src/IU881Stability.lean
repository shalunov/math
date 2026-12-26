import IU881Random
/-! The one diagonal comparison actually needed when a pushforward
of the output is Martin. The same ideal argument gives it simultaneously
for every coin tape and every degree above the join. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


def observes (M : Model.{u}) (I a f g : M.obj) (r : Real M) (d : M.obj) :=
  Fair M fun z => below M (degree r) (read M g (output M I a f d z))

def sameOnRow (M : Model.{u}) (I a f : M.obj) (x r : Real M) :=
  Fair M fun z => output M I a f (degree (join x r)) z = output M I a f (degree x) z

def stableAt (M : Model.{u}) (I a f : M.obj) (x : Real M) :=
  Fair M (sameOnRow M I a f x)

theorem sameD (I a p : M.obj) (x : Real M) (v : RV A r) :
    D A fun t => sameOnRow M I a p x (r t) := by
  apply fairD
  intro Δ B l t e k
  have a' : RV B (fun b => r (l b)) := v.v.pull e
  exact ((V.const p).rd ((V.degree (joinV (RV.const x) a')).ord (vectorV I a k))).eq
    ((V.const p).rd ((V.const _).ord (vectorV I a k)))

/-- Literal cone test for r ≤ g(H(d,Z)), with Martin on the outside. -/
theorem diagonal_comparison {I a f g : M.obj}
    (h : cones M fun d => Fair M fun z => below M d (read M g (output M I a f d z))) :
    ∃ c : Real M, ∀ r : Real M, (cones M (observes M I a f g r)) ∧
      ∀ y : Real M, TLe (join c r) y →
        (observes M I a f g r (degree y) ↔ cones M (observes M I a f g r)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun r => ?_⟩
  have e (y : Real M) (hy : TLe (join c r) y) : observes M I a f g r (degree y) :=
    (hc y ((join_l _ _).trans hy)).mono fun _ t =>
      below_trans ((below_deg _ _).mpr ((join_r _ _).trans hy)) t
  exact ⟨⟨_,e⟩,fun y hy => iff_of_true (e y hy) ⟨_,e⟩⟩

theorem stable_rows {I a f g : M.obj} (x r : Real M)
    (h : sameOnRow M I a f x r) :
    observes M I a f g r (degree (join x r)) ↔ observes M I a f g r (degree x) := by
  constructor
  · intro u; exact (u.inter h).mono fun _ v => v.2 ▸ v.1
  · intro u; exact (u.inter h).mono fun _ v => v.2.symm ▸ v.1

/-- Pad only the exceptional horizontal sections. The resulting
rectangle is formed by separation on the model's pair space. -/
def integrated (M : Model.{u}) (I a f g : M.obj) (x : Real M) :=
  cut M (twoTapes M) fun p =>
    sameOnRow M I a f x (view M (first M p)) →
      below M (degree (view M (first M p)))
        (read M g (output M I a f (degree x) (view M (second M p))))

theorem integrated_mem (I a f g : M.obj) (x : Real M) (p : M.obj) :
    M.mem p (integrated M I a f g x) ↔ M.mem p (twoTapes M) ∧
      (sameOnRow M I a f x (view M (first M p)) →
        below M (degree (view M (first M p)))
          (read M g (output M I a f (degree x) (view M (second M p))))) := by
  apply mem_cut
  have v := RV.view (firstV (V.root M))
  have z := RV.view (secondV (V.root M))
  exact (sameD I a f x v).imp (belowD (V.degree v)
    ((V.const g).rd ((V.const f).rd ((V.const _).ord (vectorV _ _ z)))))

theorem integrated_at (I a f g : M.obj) (x r z : Real M) :
    M.mem (M.ordered r.v z.v) (integrated M I a f g x) ↔
      (sameOnRow M I a f x r → below M (degree r) (read M g (output M I a f (degree x) z))) := by
  have u : M.mem (M.ordered r.v z.v) (twoTapes M) :=
    in_cross ((M.power_spec _ _).mpr r.sub) ((M.power_spec _ _).mpr z.sub)
  rw [integrated_mem,and_iff_right u,fst_pair,snd_pair,view_eq,view_eq]

theorem high_stable_failure (proper : ¬ Fair M (fun _ => False)) {I a f g : M.obj}
    (h : cones M fun d => Fair M fun z => below M d (read M g (output M I a f d z))) :
    ∃ c : Real M, ∀ x : Real M, TLe c x → stableAt M I a f x → BadSections M := by
  obtain ⟨c,hc⟩ := diagonal_comparison h
  refine ⟨c,fun x hx hs => ⟨integrated M I a f g x,
    fun _ hp => ((integrated_mem _ _ _ _ _ _).mp hp).1,fun r => ?_,fun z hz => ?_⟩⟩
  · by_cases v : sameOnRow M I a f x r
    · have e := (hc r).2 (join x r) (join_le (hx.trans (join_l _ _)) (join_r _ _))
      have u := (stable_rows x r v).mp (e.mpr (hc r).1)
      exact u.mono fun z t => (integrated_at _ _ _ _ _ _ _).mpr (fun _ => t)
    · exact (fair_true M).mono fun z _ => (integrated_at _ _ _ _ _ _ _).mpr
        fun t => (v t).elim
  · apply proper
    exact ((hz.inter hs).inter (avoid_lower (read M g (output M I a f (degree x) z)))).mono
      fun _ v => v.2 (((integrated_at _ _ _ _ _ _ _).mp v.1.1) v.1.2)
end IU881
