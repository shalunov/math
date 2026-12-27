import IU4101SingleMatching
import IU4101InternalEnumeration
import IU4101LookupBank
import IU311Objects

open IU16410 IU823FO IU4101ADRecoding IU4101RawPayload
open IU4101InternalEnumeration IU4101SingleMatching IU4101LookupBank IU4102.Native Classical
noncomputable section
namespace IU4101FinitePermutation
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 16000

def occupied (w : N M) (right : Bool) (j : N M) :=
  ∃ k : N M, k < lo w ∧ (if right then hi (look w k) else lo (look w k)) = j

theorem occupied_code {w j : Γ → N M} (right : Bool) (dw : Num A w) (dj : Num A j) :
    IU823FO.D A (fun x => occupied (w x) right (j x)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  cases right
  · exact (k.lt dw.up.lo).and ((dw.up.look k).lo.eq dj.up)
  · exact (k.lt dw.up.lo).and ((dw.up.look k).hi.eq dj.up)

theorem occupied_left (w i : N M) : occupied w false i ↔ ∃ j, Meets w i j := by
  constructor
  · rintro ⟨k,h,e⟩
    have l : lo (look w k) = i := e
    exact ⟨hi (look w k),k,h,by rw [←l,IU4101DenseMixed.pair_split]⟩
  · rintro ⟨j,k,h,e⟩
    exact ⟨k,h,by simp only [e,lo_cp, Bool.false_eq_true, ite_false]⟩

theorem occupied_right (w j : N M) : occupied w true j ↔ ∃ i, Meets w i j := by
  constructor
  · rintro ⟨k,h,e⟩
    have r : hi (look w k) = j := e
    exact ⟨lo (look w k),k,h,by rw [←r,IU4101DenseMixed.pair_split]⟩
  · rintro ⟨i,k,h,e⟩
    exact ⟨k,h,by simp only [e,hi_cp,ite_true]⟩

def missing (w : N M) (right : Bool) :=
  IU311Internal.cut M M.omega (fun a => ¬ occupied w right (asN M a))

theorem missing_code {w : Γ → N M} (right : Bool) (dw : Num A w) :
    V A (fun x => missing (w x) right) :=
  IU311Internal.vCut (V.const _) (occupied_code right dw.up (Num.norm (V.last A))).neg

theorem missing_read (w : N M) (right : Bool) (i : N M) :
    M.mem i.v (missing w right) ↔ ¬ occupied w right i := by
  have h := IU311Internal.mem_cut M.omega
    (occupied_code right (Num.const w) (Num.norm (V.root M))).neg i.v
  rwa [asN_v,and_iff_right i.ok] at h

theorem missing_unbounded (w : N M) (right : Bool) : Unbounded (missing w right) := by
  intro b
  let f (i : N M) := if right then hi (look w i) else lo (look w i)
  have df : Inside f := by
    cases right
    · exact graph_exists (((Num.const w).look (Num.norm (V.root M))).lo)
    · exact graph_exists (((Num.const w).look (Num.norm (V.root M))).hi)
  let mx := stack f (lo w)
  let j := S (cp b mx)
  refine ⟨j,ll (cpL b mx) (le_of_lt (next _)), (missing_read w right j).mpr ?_⟩
  rintro ⟨i,hi,e⟩
  have p := stack_traces_bound df hi
  change f i = j at e
  rw [e] at p
  exact (nlt (ll p (cpR b mx))) (next _)

def Extension (w i j : N M) :=
  Meets w i j ∨ ∃ n : N M, enum (missing w false) n = i ∧ enum (missing w true) n = j

theorem extension_code {w i j : Γ → N M} (dw : Num A w) (di : Num A i) (dj : Num A j) :
    IU823FO.D A (fun x => Extension (w x) (i x) (j x)) := by
  apply (meets_code dw di dj).or
  apply IU823FO.D.exN
  let n := Num.norm (V.last A)
  exact ((enum_code (missing_code false dw.up) n).eq di.up).and
    ((enum_code (missing_code true dw.up) n).eq dj.up)

theorem extension_total (w i : N M) : ∃ j, Extension w i j := by
  by_cases h : occupied w false i
  · obtain ⟨j,mj⟩ := (occupied_left _ _).mp h
    exact ⟨j,.inl mj⟩
  · obtain ⟨n,eq⟩ := enum_onto (missing_unbounded w false) ((missing_read w false i).mpr h)
    exact ⟨_,.inr ⟨n,eq,rfl⟩⟩

theorem extension_onto (w j : N M) : ∃ i, Extension w i j := by
  by_cases h : occupied w true j
  · obtain ⟨i,mi⟩ := (occupied_right _ _).mp h
    exact ⟨i,.inl mi⟩
  · obtain ⟨n,eq⟩ := enum_onto (missing_unbounded w true) ((missing_read w true j).mpr h)
    exact ⟨_,.inr ⟨n,rfl,eq⟩⟩

theorem extension_unique {w i j k l : N M} (h : Consistent w)
    (f : Extension w i j) (g : Extension w k l) : i = k ↔ j = l := by
  have free (r : Bool) (n : N M) : ¬ occupied w r (enum (missing w r) n) :=
    (missing_read w r _).mp (enum_mem (missing_unbounded w r) n)
  rcases f with u|⟨n,rfl,rfl⟩ <;> rcases g with v|⟨m,rfl,rfl⟩
  · exact h _ _ _ _ u v
  · exact ⟨fun e => (free false m (e ▸ (occupied_left _ _).mpr ⟨_,u⟩)).elim,
      fun e => (free true m (e ▸ (occupied_right _ _).mpr ⟨_,u⟩)).elim⟩
  · exact ⟨fun e => (free false n (e.symm ▸ (occupied_left _ _).mpr ⟨_,v⟩)).elim,
      fun e => (free true n (e.symm ▸ (occupied_right _ _).mpr ⟨_,v⟩)).elim⟩
  · exact ⟨fun e => congrArg (enum (missing w true)) (enum_injective (missing_unbounded w false) e),
      fun e => congrArg (enum (missing w false)) (enum_injective (missing_unbounded w true) e)⟩

def completed (w i : N M) := pick 0 (Extension w i)

theorem completed_code {w i : Γ → N M} (dw : Num A w) (di : Num A i) :
    Num A (fun x => completed (w x) (i x)) :=
  Num.pick (extension_code dw.up di.up (Num.norm (V.last A)))

theorem completed_exact {w i j : N M} (h : Consistent w) :
    completed w i = j ↔ Extension w i j := by
  constructor
  · intro e
    obtain ⟨k,hk⟩ := extension_total w i
    have e' : completed w i = k := pick_spec hk (fun q hq => (extension_unique h hq hk).mp rfl)
    exact (e'.symm.trans e) ▸ hk
  · intro hj
    exact pick_spec hj (fun q hq => (extension_unique h hq hj).mp rfl)

/-- Concrete temporary completion of a finite partial matching on one
genuine old omega fiber: pair its two increasing complement rosters.
This does not use any edge, payload, or Core extension assertion. -/
theorem actual_permutation {w : N M} (h : Consistent w) :
    ∃ g : M.obj, IU4103.maps g M.omega M.omega ∧ IU4101.inj g ∧
      IU4101.onto g (IU4102.el M.omega) ∧
      ∀ i j : N M, IU4102.val g i.v j.v ↔ Extension w i j := by
  obtain ⟨r,eq⟩ := built_graph M.omega (P:=IU4102.el M.omega)
    (completed_code (Num.const w) (Num.norm (V.root M))).v
    (fun i _ => (completed w (asN M i)).ok)
  have hval (i j : N M) : IU4102.val
      (graphSet M.omega (fun t => (completed w (asN M t)).v)) i.v j.v ↔ Extension w i j := by
    rw [eq,asN_v,and_iff_right i.ok]
    exact ⟨fun e => (completed_exact h).mp (N.ext e.symm),fun e => congrArg N.v ((completed_exact h).mpr e).symm⟩
  refine ⟨_,r,?_,?_,hval⟩
  · intro a b c ac bc
    let i : N M := ⟨a,(IU4103.typed r ac).1⟩
    let j : N M := ⟨b,(IU4103.typed r bc).1⟩
    let k : N M := ⟨c,(IU4103.typed r ac).2⟩
    exact congrArg N.v ((extension_unique h ((hval i k).mp ac) ((hval j k).mp bc)).mpr rfl)
  · intro a aω
    let j : N M := ⟨a,aω⟩
    obtain ⟨i,e⟩ := extension_onto w j
    exact ⟨i.v,(hval i j).mpr e⟩

end IU4101FinitePermutation
