import IU863Tests
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open IU16410

/-- The point of testing a pair at x does not require choosing any
    representative of f(x) coherently as x varies. -/
def PairAt (f : Real M → M.obj) (R : M.obj) (x : Real M) :=
  ∀ r : Real M, f x = degree r → test M R (degree r) (join x r)

theorem transfer_uniform {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    (R : M.obj) (c : Real M) :
    Cone (fun x => AllReps M R c (f x)) ↔ AE (AllAbove M R c) := by
  have h := push_test ht hp (all_def M R c)
  simp only [all_iff] at h
  exact h

theorem transfer_eval {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    (R : M.obj) (c : Real M) :
    Cone (fun x => EvalReps M R c (f x)) ↔ AE (EvalAt M R c) := by
  have h := push_test ht hp (eval_def M R c)
  simp only [eval_iff] at h
  exact h

theorem uniform_pair {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    {R : M.obj} {c : Real M} (h : AE (AllAbove M R c)) : Cone (PairAt f R) := by
  obtain ⟨a,ha⟩ := (transfer_uniform ht hp R c).mpr h
  refine ⟨join a c,fun x hx r e => ?_⟩
  exact ha x ((join_l a c).trans hx) r e.symm _ (join_le
    (((join_r a c).trans hx).trans (join_l x r)) (join_r x r))

theorem eval_to_uniform {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    {R : M.obj} {c : Real M} (h : AE (EvalAt M R c))
    (full : AE (fun r => EventuallyAt M R (degree r))) : AE (AllAbove M R c) := by
  apply (transfer_uniform ht hp R c).mp
  have first := (transfer_eval ht hp R c).mpr h
  have second := (push_test ht hp (eventual_def M R)).mpr full
  apply (first.both second).mono
  intro x u r e y hy
  exact (u.1 r e y hy).mpr (e.symm ▸ u.2)

theorem pair_to_uniform {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    {R : M.obj} {c : Real M} (h : AE (EvalAt M R c))
    (hit : Cone (PairAt f R)) : AE (AllAbove M R c) := by
  apply (transfer_uniform ht hp R c).mp
  obtain ⟨a,ha⟩ := ((transfer_eval ht hp R c).mpr h).both hit
  refine ⟨join a c,fun x hx r e y hy => ?_⟩
  obtain ⟨u,v⟩ := ha x ((join_l _ _).trans hx)
  apply (u r e y hy).mpr
  exact (u r e (join x r) (join_le
    (((join_r _ _).trans hx).trans (join_l x r)) (join_r x r))).mp (v r e.symm)

/-- A reduction for a *single* degree-pair test. Stability of that
    same test is the separate, still needed, diagonal input. -/
theorem pair_test_reduction {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    {R : M.obj} (hs : Stable M R) :
    Cone (PairAt f R) ↔ AE (fun r => EventuallyAt M R (degree r)) := by
  obtain ⟨c,h⟩ := hs
  exact ⟨fun t => (pair_to_uniform ht hp h t).mono
    (fun r u => ⟨join c r,u⟩),fun t => uniform_pair ht hp (eval_to_uniform ht hp h t)⟩

def OffGraph (f : Real M → M.obj) (R : M.obj) :=
  ∀ r y : Real M, test M R (degree r) y ↔ f y ≠ degree r

def Restricted (f : Real M → M.obj) (b : Real M) (R : M.obj) :=
  ∀ r y : Real M, test M R (degree r) y ↔ ∃ x, Fiber f b r y x

theorem pair_bound {D a b : M.obj} (ha : M.mem a D) (hb : M.mem b D) :
    M.mem (M.ordered a b) (M.power (M.power D)) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro w hw <;>
    rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

theorem off_graph_exists {f : Real M → M.obj} (hf : DMap f) :
    ∃ R, OffGraph f R := by
  obtain ⟨D,_,hd,_⟩ := quotient M
  have d : IU823FO.D (base M) (fun z => ∃ r y : Real M,
      z = M.ordered (degree r) (degree y) ∧ f y ≠ degree r) := by
    repeat' first | exact Field.graph hf.1 (RV.view (V.last _)) | with_reducible apply V.degree | fo5
  obtain ⟨R,e⟩ := sep (M.power (M.power D)) d
  refine ⟨R,fun r y => ⟨?_,?_⟩⟩
  · intro t
    obtain ⟨s,v,p,u⟩ := ((e _).mp t).2
    obtain ⟨a,b⟩ := op_inj (M:=M) p
    rw [hf.2 _ _ b,a]; exact u
  · intro u
    exact (e _).mpr ⟨pair_bound (M:=M) ((hd _).mpr ⟨r,rfl⟩)
      ((hd _).mpr ⟨y,rfl⟩),r,y,rfl,u⟩

theorem join_congr {r s : Real M} (h : degree r = degree s) (x : Real M) :
    degree (join x r) = degree (join x s) := by
  obtain ⟨a,b⟩ := (degree_eq _ _).mp h
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (a.trans (join_r _ _)),
    join_le (join_l _ _) (b.trans (join_r _ _))⟩

theorem restricted_exists {f : Real M → M.obj} (hf : DMap f) (b : Real M) :
    ∃ R, Restricted f b R := by
  obtain ⟨D,_,hd,_⟩ := quotient M
  have d : IU823FO.D (base M) (fun z => ∃ r y x : Real M,
      z = M.ordered (degree r) (degree y) ∧ Fiber f b r y x) := by
    unfold Fiber
    repeat' first | exact Field.graph hf.1 (RV.view (V.last _)) | with_reducible apply V.degree |
      with_reducible apply RV.join | fo5
  obtain ⟨R,e⟩ := sep (M.power (M.power D)) d
  refine ⟨R,fun r y => ⟨?_,?_⟩⟩
  · intro t
    obtain ⟨s,v,x,p,l,j,k⟩ := ((e _).mp t).2
    obtain ⟨a,w⟩ := op_inj (M:=M) p
    exact ⟨x,l,j.trans a.symm,(join_congr a x).trans (k.trans w.symm)⟩
  · rintro ⟨x,u⟩
    exact (e _).mpr ⟨pair_bound (M:=M) ((hd _).mpr ⟨r,rfl⟩)
      ((hd _).mpr ⟨y,rfl⟩),r,y,x,rfl,u⟩

def Failure (f : Real M → M.obj) (x : Real M) :=
  ∀ r : Real M, f x = degree r → ¬ TLe r x

theorem off_graph_full {f : Real M → M.obj} (ht : DegreeValued f)
    (hp : Push f) {R : M.obj} (off : OffGraph f R) :
    AE (fun r => EventuallyAt M R (degree r)) := by
  apply (push_test ht hp (eventual_def M R)).mp
  refine ⟨⟨M.empty,fun _ h => (M.empty_spec _ h).elim⟩,fun x _ => ?_⟩
  obtain ⟨r,hr⟩ := ht x
  rw [hr]
  exact (cone_avoids ht hp r).mono (fun y => (off r y).mpr)

theorem off_graph_failure {f : Real M → M.obj} (hf : DMap f)
    {R : M.obj} (off : OffGraph f R) (h : Cone (PairAt f R)) :
    Cone (Failure f) := by
  apply h.mono
  intro x u r e le
  have j := (degree_eq (join x r) x).mpr ⟨join_le (TLe.refl _) le,join_l _ _⟩
  exact (off r _).mp (u r e) ((hf.2 _ _ j).trans e)

theorem restricted_full {f : Real M → M.obj} {b : Real M}
    {R : M.obj} (hr : Restricted f b R) : Cone (PairAt f R) :=
  ⟨b,fun x hx r e => (hr r _).mpr ⟨x,hx,e,rfl⟩⟩

theorem restricted_uniform {f : Real M → M.obj} (ht : DegreeValued f)
    (hp : Push f) {b : Real M} {R : M.obj} (hr : Restricted f b R)
    (hs : Stable M R) :
    ∃ c, AE (fun r => ∀ y, TLe (join c r) y → ∃ x, Fiber f b r y x) := by
  obtain ⟨c,h⟩ := hs
  exact ⟨c,(pair_to_uniform ht hp h (restricted_full hr)).mono
    (fun r t y hy => (hr r y).mp (t y hy))⟩

end
end IU863
