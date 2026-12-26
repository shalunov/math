import IU311InternalJointCopy

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 9400

def roleDomain (M : Model.{u}) (n w : N M) :=
  cut M n.v (fun i => look w (asN M i) ≠ 0)

def roleLocations (M : Model.{u}) (n w : N M) (d f : M.obj) :=
  tab M (roleDomain M n w) fun i => slotInverse M d f (pred (look w (asN M i)))

variable {Γ : Type u} {A : Ctx M Γ}

theorem vRoleDomain {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    V A (fun i => roleDomain M (n i) (w i)) :=
  vCut hn.v (((hw.up.look (Num.norm (V.last A))).eq (Num.const 0)).neg)

theorem vRoleLocations {n w : Γ → N M} {d f : Γ → M.obj}
    (hn : Num A n) (hw : Num A w) (hd : V A d) (hf : V A f) :
    V A (fun i => roleLocations M (n i) (w i) (d i) (f i)) :=
  vTab (vRoleDomain hn hw) (vSlotInverseAll hd.up hf.up ((hw.up.look (Num.norm (V.last A))).pred))

theorem mem_roleDomain (n w : N M) (i : M.obj) :
    M.mem i (roleDomain M n w) ↔ M.mem i n.v ∧ look w (asN M i) ≠ 0 :=
  mem_cut _ ((((Num.const w).look (Num.norm (V.root M))).eq (Num.const 0)).neg) _

theorem roleLocations_spec (n w : N M) (d f : M.obj) :
    On M (roleDomain M n w) (roleLocations M n w d f) ∧
    ∀ i, M.mem i (roleDomain M n w) →
      read M (roleLocations M n w d f) i = slotInverse M d f (pred (look w (asN M i))) :=
  tab_spec _ (vSlotInverse (((Num.const w).look (Num.norm (V.root M))).pred))

theorem encode_exact_roles {n : N M} {a d f L : M.obj} (loc : Locations M n.v a d L)
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    ∃ w : N M, roleDomain M n w = a ∧ roleLocations M n w d f = L := by
  let digit (i : N M) := if M.mem i.v a then S (asN M (read M f (read M L i.v))) else 0
  let w := IU823FO.tab n digit
  have inside : Inside digit := by
    apply graph_exists
    let x := (Num.norm (V.root M)).v
    exact Num.cond (x.mem (V.const a)) (Num.norm ((V.const f).rd ((V.const L).rd x))).s (Num.const 0)
  have at_i (i : N M) (hi : i < n) : look w i = digit i := look_tab inside hi
  have eDom : roleDomain M n w = a := by
    apply M.ext
    intro x
    rw [mem_roleDomain]
    constructor
    · rintro ⟨hn,hit⟩
      let i : N M := ⟨x,bounded_nat n _ hn⟩
      by_cases e : M.mem x a
      · exact e
      · change look w (asN M i.v) ≠ 0 at hit
        rw [asN_v,at_i i hn,show digit i = 0 from ite_eq_right e] at hit
        exact (hit rfl).elim
    · intro hx
      have hn := loc.2.1 _ hx
      let i : N M := ⟨x,bounded_nat n _ hn⟩
      refine ⟨hn,?_⟩
      change look w (asN M i.v) ≠ 0
      rw [asN_v,at_i i hn,show digit i = _ from ite_eq_left hx]
      exact sn _
  refine ⟨w,eDom,On.ext (eDom ▸ (roleLocations_spec n w d f).1) loc.2.2.1 (fun x hx => ?_)⟩
  have hn := loc.2.1 _ hx
  let i : N M := ⟨x,bounded_nat n _ hn⟩
  rw [(roleLocations_spec n w d f).2 _ (eDom.symm ▸ hx)]
  change slotInverse M d f (pred (look w (asN M i.v))) = _
  rw [asN_v,at_i i hn,show digit i = _ from ite_eq_left hx,pred_s]
  exact slotInverse_value fi (loc.2.2.2.2 _ hx) (fn' _ (loc.2.2.2.2 _ hx))

def commonRoles (M : Model.{u}) (a b : M.obj) :=
  cut M a (fun i => M.mem i b)

theorem commonRoles_exact (a b i : M.obj) :
    M.mem i (commonRoles M a b) ↔ M.mem i a ∧ M.mem i b :=
  mem_cut _ ((V.root M).mem (V.const b)) _

theorem vCommonRoles {a b : Γ → M.obj} (ha : V A a) (hb : V A b) :
    V A (fun x => commonRoles M (a x) (b x)) :=
  vCut ha ((V.last A).mem hb.up)

theorem dLocations {q a d f : Γ → M.obj} (hq : V A q) (ha : V A a) (hd : V A d) (hf : V A f) :
    D A (fun s => Locations M (q s) (a s) (d s) (f s)) := by
  unfold Locations
  apply D.and (dSmall ha)
  apply D.and (dSub ha hq)
  apply D.and (dOn ha hf)
  apply D.and
  · unfold Injects
    apply D.all
    apply D.all
    apply D.imp ((V.last A).up.mem ha.up.up)
    apply D.imp ((V.last A.up).mem ha.up.up)
    exact ((hf.up.up.rd (V.last A).up).eq (hf.up.up.rd (V.last A.up))).imp
      ((V.last A).up.eq (V.last A.up))
  · apply D.all
    exact ((V.last A).mem ha.up).imp ((hf.up.rd (V.last A)).mem hd.up)

/-- Passing all tests once the whole actual finite board is drawn
from the same generic pool (with no repeated physical point). -/
theorem passed_finite_pool_board {d G P x : M.obj} (hG : RawGoodSections M d G P)
    (sm : Small M d) (hx : ArrayOn M d x) (inj : Injects M d x)
    (inP : ∀ i, M.mem i d → InPool M P (read M x i)) :
    Pass M G x := by
  intro j
  have h := (hG d x sm (fun _ h => h) hx inP inj j).2
  let b := finiteComplement M d d
  let sp : Split M d d b := complement_splits (fun _ h => h)
  obtain ⟨y,hy⟩ := blank_array b
  obtain ⟨z,hz,_,target⟩ := h y hy M.empty (small_empty M) (empty_sub _) 0
  have e : glue M d d x z = x := by
    apply On.ext (glue_spec _ _ _ _).1 hx.1
    intro i hd
    exact read_glue_left sp _ _ _ hd
  have v := (tail_iff hz.1 _ _ _ _).mp target
  rwa [e] at v

end IU311Internal

#print axioms IU311Internal.encode_exact_roles
#print axioms IU311Internal.passed_finite_pool_board
