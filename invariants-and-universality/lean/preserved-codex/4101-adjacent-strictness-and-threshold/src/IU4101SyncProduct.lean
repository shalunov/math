import IU4101SyncTasks
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101CodedForce IU4101ADRecoding
open IU4102 IU4103 IU4101InternalCollapse
universe u
variable {M : Model.{u}}
local instance (M : Model.{u}) : Membership M.obj M.obj := membership M
noncomputable section
set_option maxHeartbeats 1500000

abbrev BiTest (M : Model.{u}) := N M → M.obj → M.obj → Prop

def liftTest (R : BiTest M) : Test M := fun t z =>
  ∃ p q, pair z p q ∧ R t p q

def transpose (R : BiTest M) : BiTest M := fun n p q => R n q p

structure Paired (P Q : M.obj) (R : BiTest M) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {p q : Γ → M.obj},
    Num A i → V A p → V A q → D A (fun t => R (i t) (p t) (q t))
  dense : ∀ (i : N M) p q, p ∈ P → q ∈ Q →
    ∃ r s, r ∈ P ∧ s ∈ Q ∧ sub p r ∧ sub q s ∧ R i r s

variable {P Q W G J I B H : M.obj} {R : BiTest M}

theorem Paired.flip (r : Paired P Q R) : Paired Q P (transpose R) := by
  refine ⟨fun n u v => r.code n v u,fun i p q pp qq => ?_⟩
  obtain ⟨s,t,sp,tq,qs,pt,rs⟩ := r.dense i q p qq pp
  exact ⟨t,s,tq,sp,pt,qs,rs⟩

theorem Paired.schedule (r : Paired P Q R)
    (prod : ∀ z, z ∈ W ↔ ProductRow P Q z)
    (order : ∀ z t, Below G z t ↔ ProductBelow P Q z t) :
    Schedule W G (liftTest R) := by
  constructor
  · intro Γ A i z n v
    apply D.ex
    apply D.ex
    let p := (V.last A).up
    let q := V.last A.up
    exact ((v.up.up.eq (p.ord q)).congr (fun _ => (pair_iff _ _ _).symm)).and
      (r.code n.up.up p q)
  · intro n z zw
    obtain ⟨p,q,pp,qq,e⟩ := (prod z).mp zw
    obtain ⟨s,t,sp,tq,ps,qt,hit⟩ := r.dense n p q pp qq
    have pr : pair (M.ordered s t) s t := (pair_iff _ _ _).mpr rfl
    exact ⟨_,(prod _).mpr ⟨s,t,sp,tq,pr⟩,
      (order _ _).mpr ⟨s,t,p,q,sp,tq,pp,qq,pr,e,ps,qt⟩,s,t,pr,hit⟩

theorem first {S : Test M} (s : Schedule P G S) (Q : M.obj)
    (ext : ∀ p r, Below G r p → sub p r) :
    Paired P Q (fun i p _ => S i p) := by
  refine ⟨fun n v _ => s.code n v,fun i p q pp qq => ?_⟩
  obtain ⟨r,rp,pr,ri⟩ := s.dense i p pp
  exact ⟨r,q,rp,qq,ext _ _ pr,fun _ h => h,ri⟩

/-- Every entry actually chosen on the left must occur on the right
    in every specified right-hand row permitting it. -/
def MatchTo (I B H e : M.obj) : BiTest M := fun t p q =>
  ∃ x, IU4102.val p (lo t).v x ∧ Seek I B H (IU4101RawPayload.rank e (hi t)) x q

theorem matching {I₀ B₀ H₀ : M.obj} (l : CanFill P G I₀ B₀ H₀)
    (r : CanFill Q J I B H) (fr : Frame Q J) (e : M.obj) :
    Paired P Q (MatchTo I B H e) := by
  constructor
  · intro Γ A i p q n u v
    apply D.ex
    exact (code_val u.up n.lo.v.up (V.last A)).and
      (seek_d I B H (IU4101RawPayload.rank_code (V.const e) n.hi.up) (V.last A) v.up)
  · intro n p q pp qq
    obtain ⟨p',pP,ip,x,px⟩ := l.domain _ _ (lo n).ok pp
    obtain ⟨q',qQ,iq,s⟩ := r.seek fr (IU4101RawPayload.rank e (hi n)) x q qq
    exact ⟨p',q',pP,qQ,l.ext _ _ ip,r.ext _ _ iq,x,px,s⟩

end
end IU4101Sync
