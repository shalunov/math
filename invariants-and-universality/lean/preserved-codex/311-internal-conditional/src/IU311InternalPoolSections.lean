import IU311InternalProjectionBank

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200

def InPool (M : Model.{u}) (P x : M.obj) :=
  ∃ t : N M, ∃ y, M.mem y (Cantor M) ∧ read M (read M P t.v) y = x

def seedTag (M : Model.{u}) (P x : M.obj) :=
  asN M (pick M.empty (fun t => M.mem t M.omega ∧
    ∃ y, M.mem y (Cantor M) ∧ read M (read M P t) y = x))
def seedPoint (M : Model.{u}) (P x : M.obj) :=
  pick M.empty (fun y => M.mem y (Cantor M) ∧ read M (read M P (seedTag M P x).v) y = x)

variable {Γ : Type u} {A : Ctx M Γ} {P K f : M.obj} {x : Γ → M.obj}
theorem seedTag_num (hx : V A x) : Num A (fun t => seedTag M P (x t)) := by
  unfold seedTag
  apply Num.norm
  apply V.pick (V.const _)
  obj311

theorem seedPoint_v (hx : V A x) : V A (fun t => seedPoint M P (x t)) := by
  unfold seedPoint
  apply V.pick (V.const _)
  apply D.and ((V.last A).mem (V.const _))
  exact (((V.const P).rd (seedTag_num hx.up).v).rd (V.last A)).eq hx.up

theorem seedTag_exact {x : M.obj} (hp : Raw M P K) (h : InPool M P x) :
    ∃ y, M.mem y (Cantor M) ∧ read M (read M P (seedTag M P x).v) y = x := by
  obtain ⟨t,y,hy,e⟩ := h
  have eq : pick M.empty (fun j => M.mem j M.omega ∧
      ∃ z, M.mem z (Cantor M) ∧ read M (read M P j) z = x) = t.v :=
    pick_spec ⟨t.ok,y,hy,e⟩ fun j ⟨hj,z,hz,h⟩ =>
      congrArg N.v (hp.apart ⟨j,hj⟩ t z y hz hy (h.trans e.symm))
  unfold seedTag
  rw [eq,asN_v]
  exact ⟨y,hy,e⟩

theorem seedPoint_exact {x : M.obj} (hp : Raw M P K) (h : InPool M P x) :
    M.mem (seedPoint M P x) (Cantor M) ∧ read M (read M P (seedTag M P x).v) (seedPoint M P x) = x := by
  obtain ⟨y,hy,e⟩ := seedTag_exact hp h
  have q : seedPoint M P x = y :=
    pick_spec ⟨hy,e⟩ fun z hz => (hp.runs (seedTag M P x)).2.1 z y hz.1 hy (hz.2.trans e.symm)
  rw [q]
  exact ⟨hy,e⟩

theorem physicalSeed_exact {W x : M.obj} (hp : GenericRawPool M W P K f) (h : InPool M P x) :
    (physicalPool M f (S (seedTag M P x)) (view M (seedPoint M P x))).v = x := by
  obtain ⟨hy,e⟩ := seedPoint_exact hp.raw h
  obtain ⟨b,hb⟩ := (real_iff _ _).mp hy
  rw [hp.graph] at e
  rw [hb,view_eq,← poolMap_read]
  rwa [hb] at e

theorem encoded_physical {a x p W : M.obj} {m : N M}
    (raw : GenericRawPool M W P K f) (r : FiniteRoster M a (S m) p) (hx : ArrayOn M a x)
    (hpool : ∀ i, M.mem i a → InPool M P (read M x i))
    (inj : Injects M a x) :
    ∃ (tags : N M → N M) (vals : N M → Real M),
      Num (base M) (fun i => tags (asN M i)) ∧
      RV (base M) (fun i => vals (asN M i)) ∧
      (∀ i j, i < S m → j < S m → physicalPool M f (tags i) (vals i) =
        physicalPool M f (tags j) (vals j) → i = j) ∧
      PhysicalBoard M f m tags vals = rosterEncode M (S m) p x := by
  let readAt (k : N M) := read M x (read M p k.v)
  let tags (k : N M) := S (seedTag M P (readAt k))
  let vals (k : N M) := view M (seedPoint M P (readAt k))
  have hA (k : N M) (hk : k < S m) : M.mem (read M p k.v) a := (r.range _).mpr ⟨k.v,hk,rfl⟩
  have atK (k : N M) (hk : k < S m) : (physicalPool M f (tags k) (vals k)).v = readAt k :=
    physicalSeed_exact raw (hpool _ (hA k hk))
  let h := (V.const x).rd ((V.const p).rd (Num.norm (V.root M)).v)
  have td : Num (base M) (fun i => tags (asN M i)) := (seedTag_num h).s
  have vd : RV (base M) (fun i => vals (asN M i)) := RV.view (seedPoint_v h)
  refine ⟨tags,vals,td,vd,fun i j hi hj e => ?_,?_⟩
  · apply N.ext (r.inj _ _ hi hj (inj _ _ (hA i hi) (hA j hj) ?_))
    exact (atK i hi).symm.trans ((congrArg Real.v e).trans (atK j hj))
  · apply On.ext (tab_spec _ (vPhysicalPool f td vd).v).1 (rosterEncode_array r hx).1
    intro i hi
    let k : N M := ⟨i,bounded_nat (S m) _ hi⟩
    change read M (PhysicalBoard M f m tags vals) k.v = read M (rosterEncode M (S m) p x) k.v
    rw [physicalBoard_read f m tags vals td vd k hi,(rosterEncode_spec x).2 _ hi,atK k hi]

def RawGoodSections (M : Model.{u}) (d G P : M.obj) :=
  ∀ a x, Small M a → M.sub a d → ArrayOn M a x →
    (∀ i, M.mem i a → InPool M P (read M x i)) → Injects M a x →
    ∀ j : N M, let b := finiteComplement M d a
      OpenRel M b M.empty (tailSet M d a b x (read M G j.v)) ∧
      DenseRel M b M.empty (tailSet M d a b x (read M G j.v))

/-- Actual countably dense disjoint Cantor pools whose distinct values
in every internally finite marked slot board realize all good sections
of the already coded dense-open bank. No section proof is assumed. -/
theorem actual_raw_good_sections {d s G : M.obj} (fi : Injects M d s)
    (fn' : ∀ i, M.mem i d → M.mem (read M s i) M.omega)
    (hG : Tests M d M.empty G) :
    ∃ P K f, GenericRawPool M (boardTable M (projectionTable M d s G)) P K f ∧ RawGoodSections M d G P := by
  obtain ⟨P,K,f,raw,pass⟩ := finite_board_raw_tests (projectionTable M d s G)
    (projectionTable_open_dense hG)
  refine ⟨P,K,f,raw,fun a x small sub hx pool inj j => ?_⟩
  let b := finiteComplement M d a
  have hl : Split M d a b := complement_splits sub
  refine ⟨tail_open hl hx (hG.2 j).1,?_⟩
  obtain ⟨n,p,roster⟩ := finite_roster small
  rcases casesN n with hzero|⟨m,hm⟩
  · subst n
    have ea : a = M.empty := by
      apply M.ext
      intro y
      refine ⟨fun e => ?_,fun e => (M.empty_spec _ e).elim⟩
      obtain ⟨i,hi,_⟩ := (roster.range y).mp e
      exact (M.empty_spec _ hi).elim
    subst a
    have db : b = d := M.ext _ _ fun i => (mem_finiteComplement M.empty i).trans
      (and_iff_left (M.empty_spec i))
    change DenseRel M b M.empty (tailSet M d M.empty b x (read M G j.v))
    rw [db]
    have glue_eq (z : M.obj) (hz : ArrayOn M d z) : glue M d M.empty x z = z := by
      apply On.ext (glue_spec _ _ _ _).1 hz.1
      intro i hi
      rw [(glue_spec _ _ _ _).2 _ hi,ite_eq_right (M.empty_spec _)]
    intro y hy q hq qd width
    obtain ⟨z,hz,match',e⟩ := (hG.2 j).2 y hy q hq qd width
    exact ⟨z,hz,match',(tail_iff hz.1 _ _ _ _).mpr (by rwa [glue_eq _ hz.1])⟩
  · subst n
    obtain ⟨tags,vals,td,vd,paired,e⟩ := encoded_physical raw roster hx pool inj
    apply density_of_all_projections fi fn' sub hx
    intro k hk
    have q := (pass m (cp (slotRosterWord M s p (S m)) (cp j k)) tags vals td vd paired).2
    rw [projectionTable_read,e] at q
    exact projectionTest_recovers fi fn' small sub roster hx j k hk q

end IU311Internal

#print axioms IU311Internal.actual_raw_good_sections
