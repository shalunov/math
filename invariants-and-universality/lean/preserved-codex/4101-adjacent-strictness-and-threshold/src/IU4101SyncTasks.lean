import IU4101SyncDemand
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101CodedForce IU4101ADRecoding
open IU4102 IU4103
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance (M : Model.{u}) : Membership M.obj M.obj := membership M
noncomputable section
set_option maxHeartbeats 1500000

structure Index (I e : M.obj) : Prop where
  g : maps e I M.omega
  one : ∀ i j t, IU4102.val e i t → IU4102.val e j t → i = j

theorem Index.all {I e : M.obj} (ie : Index I e) (j : M.obj) (ji : j ∈ I) :
    ∃ m : N M, IU4101RawPayload.rank e m = j := by
  obtain ⟨n,en⟩ := total ie.g ji
  exact ⟨⟨n,(typed ie.g en).2⟩,IU4101RawPayload.rank_spec ie.one en⟩

/-- Local extension properties, verified for the concrete typed partial functions below. -/
structure CanFill (P G I B H : M.obj) : Prop where
  ext : ∀ p q, Below G q p → sub p q
  domain : ∀ k p, k ∈ M.omega → p ∈ P → ∃ q, q ∈ P ∧ Below G q p ∧ ∃ x, IU4102.val q k x
  range : ∀ i x p, i ∈ I → x ∈ read M B i → p ∈ P →
    ∃ q, q ∈ P ∧ Below G q p ∧ ∃ t z, IU4102.val (read M H i) t z ∧ IU4102.val q z x

def Seek (I B H i x p : M.obj) : Prop :=
  i ∈ I → x ∈ read M B i → ∃ t z, IU4102.val (read M H i) t z ∧ IU4102.val p z x

theorem seek_d (I B H : M.obj) {i x p : Γ → M.obj}
    (di : V A i) (dx : V A x) (dp : V A p) :
    D A (fun t => Seek I B H (i t) (x t) (p t)) := by
  refine (di.mem (V.const I)).imp ((dx.mem ((V.const B).rd di)).imp ?_)
  apply D.ex
  apply D.ex
  exact (code_val ((V.const H).rd di.up.up) (V.last A).up (V.last A.up)).and
    (code_val dp.up.up (V.last A.up) dx.up.up)

variable {P G I B H e : M.obj}

theorem CanFill.seek (c : CanFill P G I B H) (fr : Frame P G)
    (i x p : M.obj) (pp : p ∈ P) :
    ∃ q, q ∈ P ∧ Below G q p ∧ Seek I B H i x q := by
  classical
  by_cases hi : i ∈ I
  · by_cases hx : x ∈ read M B i
    · obtain ⟨q,qP,qp,tz⟩ := c.range i x p hi hx pp
      exact ⟨q,qP,qp,fun _ _ => tz⟩
    · exact ⟨p,pp,fr.1 p pp,fun _ h => (hx h).elim⟩
  · exact ⟨p,pp,fr.1 p pp,fun h => (hi h).elim⟩

/-- At a triple (slot k, digit n, target row i), first decide the actual
    entry b at k and then place its n-th value if legal in that row. -/
def Visits (I B H e : M.obj) : Test M := fun t p =>
  ∃ b, IU4102.val p (lo t).v b ∧ Seek I B H (IU4101RawPayload.rank e (hi (hi t)))
    (read M b (lo (hi t)).v) p

theorem visits (c : CanFill P G I B H) (fr : Frame P G) (e : M.obj) :
    Schedule P G (Visits I B H e) := by
  constructor
  · intro Γ A t p n v
    apply D.ex
    exact (code_val v.up n.lo.v.up (V.last A)).and
      (seek_d I B H (IU4101RawPayload.rank_code (V.const e) n.hi.hi.up)
        ((V.last A).rd n.hi.lo.v.up) v.up)
  · intro t p hp
    obtain ⟨q,qP,qp,b,kb⟩ := c.domain _ p (lo t).ok hp
    obtain ⟨r,rP,rq,hit⟩ := c.seek fr (IU4101RawPayload.rank e (hi (hi t)))
      (read M b (lo (hi t)).v) q qP
    exact ⟨r,rP,fr.2 r q p rP qP hp rq qp,b,valSub (c.ext _ _ rq) kb,hit⟩

theorem visit_hit {F : M.obj} (ie : Index I e) (hit : Hits F (Visits I B H e))
    {i k n : M.obj} (ii : i ∈ I) (kw : k ∈ M.omega) (nw : n ∈ M.omega) :
    ∃ p b, p ∈ F ∧ IU4102.val p k b ∧ Seek I B H i (read M b n) p := by
  obtain ⟨m,em⟩ := ie.all i ii
  obtain ⟨p,pf,b,bk,s⟩ := hit (cp ⟨k,kw⟩ (cp ⟨n,nw⟩ m))
  rw [lo_cp] at bk
  rw [hi_cp,hi_cp,lo_cp,em] at s
  exact ⟨p,b,pf,bk,s⟩

end
end IU4101Sync
