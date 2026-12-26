import IU881Exclude
/-! The obstruction to commutation is the actual internal relation r ≤ d. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


theorem row_le (z : Real M) (i : N M) : TLe (row M z i) z := by
  apply ((Computes.self (bitIn z)).ap ((Computes.kon i).pair Computes.ident)).cong
  intro j
  unfold bit
  rw [row_spec]

theorem avoid_lower (d : M.obj) : Fair M fun r => ¬ below M (degree r) d := by
  by_cases e : M.mem d (degrees M)
  · obtain ⟨y,rfl⟩ := (mem_degrees _).mp e
    let g := fun n => (downReal M y (asN M n)).v
    have v : V (base M) g := (downV (RV.const y) (Num.norm (V.root _))).v
    apply (Slots.avoid_list (graphOn M M.omega g) 0).mono
    intro r hr h
    obtain ⟨i,hi⟩ := down_surj ((row_le r 0).trans ((below_deg _ _).mp h))
    apply hr i
    rw [rd_graph v i.ok]
    unfold g; rw [asN_v,hi]
  · apply (fair_true M).mono
    rintro _ _ ⟨_,_,_,rfl,_⟩
    exact e (in_degrees _)

def co (M : Model.{u}) (X B : M.obj) := cut M X fun x => ¬ M.mem x B
theorem mem_co (X B x : M.obj) :
    M.mem x (co M X B) ↔ M.mem x X ∧ ¬ M.mem x B := mem_cut _ (by fo) _
theorem co_sub (X B : M.obj) : M.sub (co M X B) X := fun _ h => ((mem_co _ _ _).mp h).1

theorem pull_co {X Y f : M.obj} (hf : Maps M X Y f) (B : M.obj) :
    pull M X f (co M Y B) = co M X (pull M X f B) := by
  apply M.ext; intro x; rw [mem_pull,mem_co,mem_co,mem_pull]
  apply and_congr_right; intro hx
  rw [and_iff_right (hf.2 _ hx),and_iff_right hx]

theorem pull_push {X Y f : M.obj} (hf : Maps M X Y f) (g B : M.obj) :
    pull M X (graphOn M X (fun t => read M g (read M f t))) B =
      pull M X f (pull M Y g B) := by
  have d : V (base M) (fun t => read M g (read M f t)) := by fo
  apply M.ext; intro x
  rw [mem_pull,mem_pull,mem_pull]
  exact and_congr_right fun hx => by rw [and_iff_right (hf.2 _ hx),rd_graph d hx]

def commEvent (M : Model.{u}) (X U A : M.obj) :=
  cut M X fun x => Fair M fun r =>
    (M.mem (fiber M X A r.v) U ↔ M.mem (M.ordered r.v x) A)

theorem inside_commEvent (X U A x : M.obj) :
    M.mem x (commEvent M X U A) ↔ M.mem x X ∧
      Fair M (fun r => M.mem (fiber M X A r.v) U ↔ M.mem (M.ordered r.v x) A) := by
  apply mem_cut; apply fairD
  intro Δ B l t a v
  exact ((fiberV X A v.v).mem (V.const _)).iff
    ((v.v.ord ((V.root _).pull a)).mem (V.const _))

def commutes (M : Model.{u}) (X U : M.obj) :=
  ∀ A, M.sub A (cross M (M.power M.omega) X) → M.mem (commEvent M X U A) U

def reindex (M : Model.{u}) (X f A : M.obj) :=
  cut M (cross M (M.power M.omega) X) fun p =>
    M.mem (M.ordered (first M p) (read M f (second M p))) A

theorem reindex_mem (X f A p : M.obj) :
    M.mem p (reindex M X f A) ↔ M.mem p (cross M (M.power M.omega) X) ∧
      M.mem (M.ordered (first M p) (read M f (second M p))) A :=
  mem_cut _ (((firstV (V.root _)).ord ((V.const _).rd (secondV (V.root _)))).mem (V.const _)) _

theorem reindex_at (f A : M.obj) (r : Real M) {X x} (hx : M.mem x X) :
    M.mem (M.ordered r.v x) (reindex M X f A) ↔ M.mem (M.ordered r.v (read M f x)) A := by
  rw [reindex_mem,fst_pair,snd_pair,and_iff_right (in_cross ((M.power_spec _ _).mpr r.sub) hx)]

theorem reindex_fiber {X Y f : M.obj} (hf : Maps M X Y f) (A : M.obj) (r : Real M) :
    fiber M X (reindex M X f A) r.v = pull M X f (fiber M Y A r.v) := by
  apply M.ext; intro x; rw [mem_fiber,mem_pull,mem_fiber]
  exact and_congr_right fun hx => by rw [reindex_at _ _ _ hx,and_iff_right (hf.2 _ hx)]

theorem commutes.push {X Y U V : M.obj} (u : commutes M X U)
    (red : RK M Y V X U) : commutes M Y V := by
  obtain ⟨f,hf,law⟩ := red
  intro A _
  have h := u (reindex M X f A) (fun _ hx => ((reindex_mem _ _ _ _).mp hx).1)
  rw [law _ (fun _ hx => ((inside_commEvent _ _ _ _).mp hx).1)]
  suffices e : pull M X f (commEvent M Y V A) = commEvent M X U (reindex M X f A) by
    rwa [e]
  apply M.ext; intro x
  rw [mem_pull,inside_commEvent,inside_commEvent]
  apply and_congr_right; intro hx
  rw [and_iff_right (hf.2 _ hx)]
  apply fair_congr; intro r
  rw [reindex_at _ _ _ hx,reindex_fiber hf,law _ (fiber_sub _ _ _)]

def compare (M : Model.{u}) :=
  cut M (cross M (M.power M.omega) (degrees M)) fun t =>
    below M (degree (view M (first M t))) (second M t)

theorem compare_mem (p : M.obj) : M.mem p (compare M) ↔
    M.mem p (cross M (M.power M.omega) (degrees M)) ∧
      below M (degree (view M (first M p))) (second M p) :=
  mem_cut _ (belowD (V.degree (RV.view (firstV (V.root _)))) (secondV (V.root _))) _

theorem compare_at (r : Real M) {x : M.obj} (hx : M.mem x (degrees M)) :
    M.mem (M.ordered r.v x) (compare M) ↔ below M (degree r) x := by
  rw [compare_mem,fst_pair,snd_pair,view_eq,and_iff_right
    (in_cross ((M.power_spec _ _).mpr r.sub) hx)]

theorem compare_full (r : Real M) :
    M.mem (fiber M (degrees M) (compare M) r.v) (martin M) := by
  apply (mem_martin _).mpr
  refine ⟨fiber_sub _ _ _,r,fun x hx => ?_⟩
  change M.mem (degree x) (fiber M (degrees M) (compare M) r.v)
  rw [mem_fiber,compare_at _ (in_degrees x)]
  exact ⟨in_degrees _,(below_deg _ _).mpr hx⟩

theorem martin_fails (proper : ¬ Fair M (fun _ => False)) :
    ¬ commutes M (degrees M) (martin M) := by
  intro h
  have u := h (compare M) (fun _ hp => ((compare_mem _).mp hp).1)
  obtain ⟨b,hb⟩ := ((mem_martin _).mp u).2
  obtain ⟨hx,t⟩ := (inside_commEvent _ _ _ _).mp (hb b (TLe.refl _))
  apply proper
  exact (t.inter (avoid_lower _)).mono fun r v =>
    v.2 ((compare_at _ hx).mp (v.1.mp (compare_full r)))
end IU881
