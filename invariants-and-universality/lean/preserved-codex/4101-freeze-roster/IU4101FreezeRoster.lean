import IU4101FrozenAncestors
import IU4101MixedLookup

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101SingleMatching IU4101SingleTreeDock
open IU4101OrderedNumericWords IU4101MixedLookup IU4101PhysicalFreeze IU4101FrozenAncestors IU4102.Native Classical
noncomputable section
namespace IU4101FreezeRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 17000
def ranked (r : M.obj) (i : N M) := asN M (read M r i.v)

def rowFreeze (P : RawPlan M) (L W r p q : M.obj) (c i : N M) :=
  freeze P L W (ranked r i) (read M p i.v) (read M q i.v) c

theorem row_freeze_code (P : RawPlan M) (L W : M.obj) {r p q : Γ → M.obj} {c i : Γ → N M}
    (rr : V A r) (dp : V A p) (dq : V A q) (dc : Num A c) (di : Num A i) :
    Num A (fun x => rowFreeze P L W (r x) (p x) (q x) (c x) (i x)) :=
  freeze_code P L W (Num.norm (rr.rd di.v)) (dp.rd di.v) (dq.rd di.v) dc

def freezeRoster (P : RawPlan M) (L W r p q : M.obj) (c : N M) :=
  iter (tab 0 (fun _ => (0 : N M))) (fun i z => append z (rowFreeze P L W r p q c i))

theorem roster_code (P : RawPlan M) (L W : M.obj) {r p q : Γ → M.obj} {c n : Γ → N M}
    (rr : V A r) (dp : V A p) (dq : V A q) (dc : Num A c) (dn : Num A n) :
    Num A (fun x => freezeRoster P L W (r x) (p x) (q x) (c x) (n x)) :=
  Num.iter (s:=fun x i z => append z (rowFreeze P L W (r x) (p x) (q x) (c x) i))
    (Num.const (tab 0 (fun _ => (0 : N M)))) dn
    (append_code (Num.norm (V.last A.up))
      (row_freeze_code P L W rr.up.up dp.up.up dq.up.up dc.up.up (Num.norm (V.last A)).up))

theorem roster_step (P : RawPlan M) (L W r p q : M.obj) (c : N M) :
    Step (fun i z => append z (rowFreeze P L W r p q c i)) :=
  fun i z => append_code z (row_freeze_code P L W (V.const r) (V.const p) (V.const q) (Num.const c) i)

private theorem append_membership {u v i j : N M} : Meets (append u v) i j ↔ Meets u i j ∨ Meets v i j := by
  constructor
  · rintro ⟨k,h,r⟩
    have hb : k < plus (lo u) (lo v) := append_length u v ▸ h
    rcases append_index_cases _ _ k hb with ku|⟨n,nv,rfl⟩
    · exact .inl ⟨k,ku,((append_left u v).2 k ku).symm.trans r⟩
    · exact .inr ⟨n,nv,(append_read_right u v nv).symm.trans r⟩
  · rintro (⟨k,ku,e⟩|⟨k,kv,e⟩)
    · exact ⟨k,tll ku (append_left u v).1,((append_left u v).2 k ku).trans e⟩
    · exact ⟨plus (lo u) k,(append_length u v).symm ▸ plus_strict_right _ kv,(append_read_right u v kv).trans e⟩

theorem roster_membership (P : RawPlan M) (L W r p q : M.obj) (c n i j : N M) :
    Meets (freezeRoster P L W r p q c n) i j ↔ ∃ k : N M, k < n ∧ Meets (rowFreeze P L W r p q c k) i j := by
  let G (n : N M) := Meets (freezeRoster P L W r p q c n) i j ↔
    ∃ k : N M, k < n ∧ Meets (rowFreeze P L W r p q c k) i j
  have dc : IU823FO.D (base M) (fun x => G (asN M x)) := by
    let n := Num.norm (V.root M)
    let k := Num.norm (V.last (base M))
    let left := meets_code (roster_code P L W (V.const r) (V.const p) (V.const q) (Num.const c) n)
      (Num.const i) (Num.const j)
    let right := IU823FO.D.exN (r:=fun x m => m < asN M x ∧ Meets (rowFreeze P L W r p q c m) i j) ((k.lt n.up).and
      (meets_code (row_freeze_code P L W (V.const r) (V.const p) (V.const q) (Num.const c) k)
        (Num.const i) (Num.const j)))
    exact left.iff right
  apply IU823FO.D.ind (r:=G) dc _ _ n
  · unfold G freezeRoster
    rw [iter_zero _ (roster_step P L W r p q c)]
    constructor
    · rintro ⟨k,h,_⟩
      have e : lo (tab 0 (fun _ => (0 : N M))) = 0 := lo_tab _ _
      exact (lt0 _ (e ▸ h)).elim
    · rintro ⟨k,h,_⟩
      exact (lt0 _ h).elim
  · intro k ih
    unfold G at ih ⊢
    unfold freezeRoster
    rw [iter_succ _ (roster_step P L W r p q c),append_membership]
    change (Meets (freezeRoster P L W r p q c k) i j ∨ Meets (rowFreeze P L W r p q c k) i j) ↔ _
    rw [ih]
    constructor
    · rintro (⟨m,h,z⟩|z)
      · exact ⟨m,IU823FO.trans h (next _),z⟩
      · exact ⟨k,next _,z⟩
    · rintro ⟨m,h,z⟩
      rcases ltS.mp h with rfl|h
      · exact .inr z
      · exact .inl ⟨m,h,z⟩

def Respects (P : RawPlan M) (U : M.obj) (w : N M) :=
  ∀ i j : N M, Meets w i j → SameRank i j ∧ IU4102.rel U (rank P.I (lo i)) (hi i).v (hi j).v

theorem respects_coherence {P : RawPlan M} {L W U : M.obj} {w : N M}
    (act : TreeAction M.omega P.a L W U) (h : Respects P U w) :
    Consistent w ∧
    ∀ i j k l : N M, Meets w i j → Meets w k l → (Parent P.a L W P.I i k ↔ Parent P.a L W P.I j l) := by
  constructor
  · intro i j k l hm hn
    obtain ⟨ri,ri'⟩ := h i j hm
    obtain ⟨rj,rj'⟩ := h k l hn
    change lo i = lo j at ri
    change lo k = lo l at rj
    constructor
    · rintro rfl
      have rk : lo j = lo l := ri.symm.trans rj
      have sl := act.single ri' rj'
      calc
        j = cp (lo j) (hi j) := (IU4101DenseMixed.pair_split j).symm
        _ = cp (lo l) (hi l) := by rw [rk,N.ext sl]
        _ = l := IU4101DenseMixed.pair_split l
    · rintro rfl
      have rk : lo i = lo k := ri.trans rj.symm
      have rm := congrArg (rank P.I) rk
      have sl := act.distinct ri' (rm.symm ▸ rj')
      calc
        i = cp (lo i) (hi i) := (IU4101DenseMixed.pair_split i).symm
        _ = cp (lo k) (hi k) := by rw [rk,N.ext sl]
        _ = k := IU4101DenseMixed.pair_split k
  · intro i j k l hi hj
    obtain ⟨ri,ri'⟩ := h i j hi
    obtain ⟨rj,rj'⟩ := h k l hj
    change lo i = lo j at ri
    change lo k = lo l at rj
    have par := act.parent _ _ _ _ _ _ ri' rj'
    unfold Parent
    rw [←ri,←rj]
    exact par

structure Rows (P : RawPlan M) (L W U r p q : M.obj) (n : N M) : Prop where
  activeRanks : ∀ i : N M, i < n → active P (ranked r i)
  limitRanks : ∀ i : N M, i < n → IU4102.lim (rank P.I (ranked r i))
  source : ∀ i : N M, i < n → IU4103.maps (read M p i.v) M.omega M.omega
  moved : ∀ i : N M, i < n → MovedPath M.omega L W U (rank P.I (ranked r i)) (read M p i.v) (read M q i.v)

/-- Exact jointly ancestor-closed finite freeze for the entire actual
path roster, including matches on distinct original ladders. All
matches are read from the same true temporary completion. -/
theorem whole_roster_freeze {P : RawPlan M} {L W U : M.obj} (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U) {r p q : M.obj} {n : N M}
    (rows : Rows P L W U r p q n) (c : N M) :
    let w := freezeRoster P L W r p q c n
    Respects P U w ∧ Consistent w ∧
    (∀ i j k l : N M, Meets w i j → Meets w k l → (Parent P.a L W P.I i k ↔ Parent P.a L W P.I j l)) ∧
    (∀ i j k : N M, Meets w i j → active P (lo k) → Parent P.a L W P.I i k →
      ∃ l, Meets w k l ∧ Parent P.a L W P.I j l) := by
  let w := freezeRoster P L W r p q c n
  have respects : Respects P U w := by
    intro i j h
    obtain ⟨k,kn,kr⟩ := (roster_membership P L W r p q c n i j).mp h
    exact (frozen_parent_closed trees act (rows.activeRanks k kn) (rows.limitRanks k kn)
      (rows.source k kn) (rows.moved k kn) c).1 i j kr
  obtain ⟨lc,lp⟩ := respects_coherence act respects
  refine ⟨respects,lc,lp,fun i j k h a p' => ?_⟩
  obtain ⟨b,bn,bh⟩ := (roster_membership P L W r p q c n i j).mp h
  obtain ⟨l,kl,jl⟩ := every_actual_parent_frozen trees act (rows.activeRanks b bn) (rows.limitRanks b bn)
    (rows.source b bn) (rows.moved b bn) bh a p'
  exact ⟨l,(roster_membership P L W r p q c n k l).mpr ⟨b,bn,kl⟩,jl⟩

end IU4101FreezeRoster
