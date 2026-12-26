import IU311InternalChoiceBanks
import IU311InternalShapeSpools

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 6400

def columnCode (M : Model.{u}) (n : N M) (c : M.obj) :=
  IU823FO.tab n (fun i => if M.mem i.v c then 1 else 0)
def columnDecode (M : Model.{u}) (n w : N M) :=
  cut M n.v fun i => look w (asN M i) = 1

variable {Γ : Type u} {A : Ctx M Γ}

theorem columnCode_num {n : Γ → N M} {c : Γ → M.obj} (hn : Num A n) (hc : V A c) :
    Num A (fun t => columnCode M (n t) (c t)) := by
  apply Num.tab hn
  exact Num.cond ((Num.norm (V.last A)).v.mem hc.up) (Num.const 1) (Num.const 0)

theorem vColumnDecode {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    V A (fun t => columnDecode M (n t) (w t)) :=
  vCut hn.v ((hw.up.look (Num.norm (V.last A))).eq (Num.const 1))

theorem columnDecode_iff (n w : N M) (x : M.obj) :
    M.mem x (columnDecode M n w) ↔ M.mem x n.v ∧ look w (asN M x) = 1 :=
  mem_cut _ (((Num.const w).look (Num.norm (V.root M))).eq (Num.const 1)) _

theorem columnDecode_exact {n : N M} {c : M.obj} (h : M.sub c n.v) :
    columnDecode M n (columnCode M n c) = c := by
  have inside : Inside (fun i : N M => if M.mem i.v c then (1 : N M) else 0) := graph_exists
    (Num.cond ((Num.norm (V.root M)).v.mem (V.const c)) (Num.const 1) (Num.const 0))
  apply M.ext
  intro x
  rw [columnDecode_iff]
  refine ⟨fun ⟨hx,q⟩ => ?_,fun hc => ⟨h x hc,?_⟩⟩
  · let i : N M := ⟨x,bounded_nat n _ hx⟩
    rw [show x = i.v from rfl,asN_v,show look (columnCode M n c) i = _ from look_tab inside hx] at q
    by_cases e : M.mem x c
    · exact e
    · rw [ite_eq_right e] at q
      exact ((sn 0) q.symm).elim
  · let i : N M := ⟨x,bounded_nat n _ (h x hc)⟩
    change look (columnCode M n c) (asN M i.v) = 1
    rw [asN_v,show look (columnCode M n c) i = _ from look_tab inside (h x hc),ite_eq_left hc]

theorem columnCode_inj {n : N M} {c d : M.obj}
    (hc : M.sub c n.v) (hd : M.sub d n.v) (h : columnCode M n c = columnCode M n d) : c = d := by
  have e := congrArg (columnDecode M n) h
  rwa [columnDecode_exact hc,columnDecode_exact hd] at e

def decodeShapeFamily (M : Model.{u}) (n w : N M) :=
  cut M (M.power n.v) (fun c => c ≠ M.empty ∧
    ∃ i : N M, i < lo w ∧ columnDecode M n (look w i) = c)

theorem vDecodeShapeFamily {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    V A (fun t => decodeShapeFamily M (n t) (w t)) := by
  apply vCut (vPower hn.v)
  apply D.and (D.neg ((V.last A).eq (V.const M.empty)))
  apply D.exN
  let k := Num.norm (V.last A.up)
  exact (k.lt hw.up.up.lo).and ((vColumnDecode hn.up.up (hw.up.up.look k)).eq (V.last A).up)

theorem decodeShapeFamily_iff (n w : N M) (c : M.obj) :
    M.mem c (decodeShapeFamily M n w) ↔
      M.sub c n.v ∧ c ≠ M.empty ∧ ∃ i : N M, i < lo w ∧ columnDecode M n (look w i) = c := by
  have δ : D (base M) (fun c => c ≠ M.empty ∧
      ∃ i : N M, i < lo w ∧ columnDecode M n (look w i) = c) := by
    apply D.and (D.neg ((V.root M).eq (V.const M.empty)))
    apply D.exN
    let k := Num.norm (V.last (base M))
    exact (k.lt (Num.const w).lo).and ((vColumnDecode (Num.const n) ((Num.const w).look k)).eq (V.root M).up)
  exact (mem_cut _ δ _).trans (and_congr (M.power_spec _ _) Iff.rfl)

theorem encode_actual_shape {n : N M} (t : M.obj) :
    ∃ w : N M, decodeShapeFamily M n w = shapeRoster M n.v t := by
  let C := shapeRoster M n.v t
  obtain ⟨m,p,ro⟩ := finite_roster (finite_shapeRoster n.v t n.ok)
  let digit (k : N M) := columnCode M n (read M p k.v)
  let w := IU823FO.tab m digit
  have ins : Inside digit := graph_exists
    (columnCode_num (Num.const n) ((V.const p).rd (Num.norm (V.root M)).v))
  have len : lo w = m := lo_tab _ _
  have sub {c} (hc : M.mem c C) : M.sub c n.v := by
    obtain ⟨meet,h⟩ := (shapeRoster_exact n.v t c).mp hc
    obtain ⟨_,_,_,defn⟩ := meet.resolve_left h
    exact fun i hi => ((defn i).mp hi).1
  refine ⟨w,M.ext _ _ fun c => ?_⟩
  rw [decodeShapeFamily_iff,len]
  refine ⟨?_,?_⟩
  · rintro ⟨_,_,i,hi,eq⟩
    have hC : M.mem (read M p i.v) C := (ro.range _).mpr ⟨i.v,hi,rfl⟩
    rw [look_tab ins hi,columnDecode_exact (sub hC)] at eq
    exact eq ▸ hC
  · intro hC
    obtain ⟨k,hk,e⟩ := (ro.range c).mp hC
    let i : N M := ⟨k,bounded_nat m _ hk⟩
    refine ⟨sub hC,((shapeRoster_exact _ _ _).mp hC).2,i,hk,?_⟩
    rw [look_tab ins hk,columnDecode_exact (sub (e.symm ▸ hC))]
    exact e

theorem vFirstCodeAll {x : Γ → M.obj} (hx : V A x) : V A (fun t => firstCode M (x t)) := by
  unfold firstCode
  apply V.pick (V.const _)
  obj311
theorem vSecondCodeAll {x : Γ → M.obj} (hx : V A x) : V A (fun t => secondCode M (x t)) := by
  unfold secondCode
  apply V.pick (V.const _)
  obj311

theorem vStreamSlotsAll {C : Γ → M.obj} (hC : V A C) : V A (fun t => streamSlots M (C t)) := by
  unfold streamSlots PairBound plusSet
  obj311

theorem vStreamLayoutAll {C : Γ → M.obj} (hC : V A C) : V A (fun t => streamLayout M (C t)) :=
  vTab (vStreamSlotsAll hC) (vFirstCodeAll (V.last A))

def canonicalNumber (M : Model.{u}) (n : N M) (C : M.obj) :=
  tab M (streamSlots M C) fun z =>
    (cp (columnCode M n (firstCode M z)) (asN M (secondCode M z))).v

theorem canonicalNumber_fun {n : Γ → N M} {z : Γ → M.obj} (hn : Num A n) (hz : V A z) :
    Num A (fun s => cp (columnCode M (n s) (firstCode M (z s))) (asN M (secondCode M (z s)))) :=
  (columnCode_num hn (vFirstCodeAll hz)).cp (Num.norm (vSecondCodeAll hz))

theorem vCanonicalNumber {n : Γ → N M} {C : Γ → M.obj} (hn : Num A n) (hC : V A C) :
    V A (fun s => canonicalNumber M (n s) (C s)) :=
  vTab (vStreamSlotsAll hC) (canonicalNumber_fun hn.up (V.last A)).v

theorem canonicalNumber_spec {n : N M} {C : M.obj} (h : ∀ c, M.mem c C → M.sub c n.v) :
    On M (streamSlots M C) (canonicalNumber M n C) ∧
    Injects M (streamSlots M C) (canonicalNumber M n C) ∧
    ∀ i, M.mem i (streamSlots M C) → M.mem (read M (canonicalNumber M n C) i) M.omega := by
  have spec := tab_spec (streamSlots M C) (canonicalNumber_fun (Num.const n) (V.root M)).v
  have e (c k) (hc : M.mem c C) (hk : M.mem k M.omega) :
      read M (canonicalNumber M n C) (M.ordered c k) =
        (cp (columnCode M n c) (⟨k,hk⟩ : N M)).v := by
    have u := spec.2 _ ((streamSlots_exact C _).mpr ⟨c,k,hc,hk,rfl⟩)
    rwa [firstCode_exact,secondCode_exact,show asN M k = (⟨k,hk⟩ : N M) from asN_v (⟨k,hk⟩ : N M)] at u
  refine ⟨spec.1,?_,?_⟩
  · intro x y hx hy eq
    obtain ⟨c,k,hc,hk,rfl⟩ := (streamSlots_exact C x).mp hx
    obtain ⟨d,l,hd,hl,rfl⟩ := (streamSlots_exact C y).mp hy
    rw [e c k hc hk,e d l hd hl] at eq
    have left := congrArg lo (N.ext eq)
    have right := congrArg hi (N.ext eq)
    rw [lo_cp,lo_cp] at left
    rw [hi_cp,hi_cp] at right
    have er : k = l := congrArg N.v right
    rw [columnCode_inj (h _ hc) (h _ hd) left,er]
  · intro x hx
    obtain ⟨c,k,hc,hk,rfl⟩ := (streamSlots_exact C x).mp hx
    rw [e c k hc hk]
    exact (cp _ _).ok

end IU311Internal

#print axioms IU311Internal.encode_actual_shape
#print axioms IU311Internal.canonicalNumber_spec
