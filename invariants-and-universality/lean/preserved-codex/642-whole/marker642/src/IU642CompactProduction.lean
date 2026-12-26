import IU642MarkerFusion
import IU642Local

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

/-- The supplied real parameter alone produces a compact copy in the
comeager domain and a compressed tree in that same lifted compact image.
The construction runs in arbitrary membership models, without choice in M. -/
theorem compact_production {r : Real M} (h : LocalLift r) :
    ∃ m t, CompactData r (ends r) (markerTable r) m t := by
  obtain ⟨_,_,dense,dec,cont,red,_⟩ := h
  have d : DenseTests r := by
    intro j v
    obtain ⟨a,hv,t⟩ := dense v
    exact ⟨a,hv,t j⟩
  let f := fun x => fromCode r (markerMap r x)
  have df : MapCode f := fun u => read_local r (table_local (markerIn r) u)
  have cf : Continuous f := by
    intro x n
    obtain ⟨l,k⟩ := cont _ (marker_meets d x) n
    obtain ⟨j,q⟩ := table_cont (markerIn r) x l
    exact ⟨j,fun y g => k _ (marker_meets d y) (q _ g)⟩
  have hf (x y) : Harm x y ↔ Harm (f x) (f y) :=
    (markerReduces d x y).trans (red _ _ (marker_meets d x) (marker_meets d y))
  obtain ⟨m,t,p,u,rng,acc⟩ := internal_block_copy df cf hf
  refine ⟨m,t,markerTree r,p,markerReduces d,u,marker_meets d,?_,acc⟩
  intro x
  obtain ⟨y,e⟩ := rng x
  exact ⟨y,(dec _ (marker_meets d y) _).mpr e⟩

theorem full_local_data (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ J s r, Bijection M B J ∧ Strategy J s ∧ Codes s r ∧ LocalLift r ∧
      ∀ x, Gdelta r x → Rel J x (fromCode r x) ∧ M.mem (cls (fromCode r x)) B := by
  obtain ⟨J,s,r,b,d,c,_,hit,u⟩ := localized_lift.{u,u} ad h
  let e : Layer M M := ⟨id,fun _ _ => Iff.rfl,fun _ x _ => ⟨x,rfl⟩⟩
  obtain ⟨a,k,_⟩ := u M e r rfl
  refine ⟨J,s,r,b,d,c,a,fun x hx => ?_⟩
  have eq : fromCode r x = lift s x := k x hx
  rw [eq]; exact hit x hx

/-- Unconditional production on every internally equipotent subset. -/
theorem full_compact_data (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ r m t, LocalLift r ∧ CompactData r (ends r) (markerTable r) m t ∧
      ∀ x, M.mem (cls (tableMap t x)) B := by
  obtain ⟨_,_,r,_,_,_,u,hit⟩ := full_local_data ad h
  obtain ⟨m,t,c⟩ := compact_production u
  refine ⟨r,m,t,u,c,fun x => ?_⟩
  obtain ⟨y,d⟩ := c.2.2.2.2.2.1 x
  have q := c.2.2.2.2.1 y
  rw [← (u.2.2.2.1 _ q _).mp d]
  exact (hit _ q).2

theorem full_blocks (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ m t, Tree m t ∧ Reduces t ∧ (∀ x, M.mem (cls (tableMap t x)) B) ∧
      ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y) := by
  obtain ⟨_,m,t,_,c,hit⟩ := full_compact_data ad h
  exact ⟨m,t,c.2.1,c.2.2.2.1,hit,c.2.2.2.2.2.2⟩

/-- Every relative layer containing the real code can carry out the
construction itself. Its trees continue to work for new ambient streams. -/
theorem layer_production (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ (J : M.obj) (s : Fn M) (r : Real M), Bijection M B J ∧ Strategy J s ∧ Codes s r ∧
      ∀ (I : Model.{v}) (e : Layer I M) (p : Real I), e.real p = r →
        ∃ m t, CompactData p (ends p) (markerTable p) m t ∧
          CompactData r (e.fn (ends p)) (e.fn (markerTable p)) (e.fn m) (e.fn t) ∧
          (∀ x, ∃ y, lift s (tableMap (e.fn (markerTable p)) y) = tableMap (e.fn t) x) ∧
          ∀ x, M.mem (cls (tableMap (e.fn t) x)) B := by
  obtain ⟨J,s,r,b,d,c,_,_,u⟩ := localized_lift.{v,u} ad h
  refine ⟨J,s,r,b,d,c,fun I e p eq => ?_⟩
  obtain ⟨localLift,_,abs,hit⟩ := u I e p eq
  obtain ⟨m,t,a⟩ := compact_production localLift
  have j := hit _ _ _ _ a
  exact ⟨m,t,a,(abs _ _ _ _ a.1.1 a.1.2.1 a.2.1.1 a.2.1.2.1).mpr a,j.1,j.2.1⟩
end IU823FO.CM642
