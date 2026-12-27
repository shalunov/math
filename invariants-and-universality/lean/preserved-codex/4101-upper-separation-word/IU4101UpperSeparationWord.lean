import IU4101SuccessorDigits
import IU4101MiddleLabel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitActualDigits IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload IU4101LimitLocation
open IU4101SuccessorDigits IU4101OrderedNumericWords IU4102.Native Classical
noncomputable section
namespace IU4101UpperSeparationWord
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 52000000
set_option maxRecDepth 14500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def splitAt (P : RawPlan M) (B C E D Z : M.obj) (s r a b x : N M) :=
  actualRho P B C E D Z s r a (symbolAt P B C E D s x) ≠
    actualRho P B C E D Z s r b (symbolAt P B C E D s x)

theorem split_at_code (P : RawPlan M) (B C E : M.obj)
    {D Z : Γ → M.obj} {s r a b x : Γ → N M} (dD : V A D) (dZ : V A Z)
    (ds : Num A s) (dr : Num A r) (da : Num A a) (db : Num A b) (dx : Num A x) :
    IU823FO.D A (fun t => splitAt P B C E (D t) (Z t) (s t) (r t) (a t) (b t) (x t)) :=
  let g := symbol_at_code P B C E dD ds dx
  ((actual_rho_code P B C E dD dZ g ds dr da).eq
    (actual_rho_code P B C E dD dZ g ds dr db)).neg

def firstSplit (P : RawPlan M) (B C E D Z : M.obj) (s r a b : N M) :=
  pick 0 (TraceP.Least (splitAt P B C E D Z s r a b))

theorem first_split_code (P : RawPlan M) (B C E : M.obj)
    {D Z : Γ → M.obj} {s r a b : Γ → N M} (dD : V A D) (dZ : V A Z)
    (ds : Num A s) (dr : Num A r) (da : Num A a) (db : Num A b) :
    Num A (fun t => firstSplit P B C E (D t) (Z t) (s t) (r t) (a t) (b t)) := by
  unfold firstSplit TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and (split_at_code P B C E dD.up dZ.up ds.up dr.up da.up db.up i)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp (split_at_code P B C E dD.up.up dZ.up.up ds.up.up dr.up.up da.up.up db.up.up j).neg

theorem first_split_spec {P : RawPlan M} {L C E Q W T A₀ G K M' B F' S Y p D Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r a b : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (plane : IU4102.val T (rank P.I r) Z)
    (ne : ActualRoot P B C E D r a ≠ ActualRoot P B C E D r b) :
    TraceP.Least (splitAt P B C E D Z s r a b) (firstSplit P B C E D Z s r a b) := by
  have exists_split : ∃ x : N M, splitAt P B C E D Z s r a b x := by
    apply Classical.byContradiction
    intro no
    apply ne
    apply (actual_rho_kernel diagram tw lad ha dx sa ra sr plane).mp
    intro y hy
    obtain ⟨t,eq⟩ := (alphabet_members P B C E D s y).mp hy
    rw [eq]
    exact Classical.byContradiction (fun k => no ⟨t,k⟩)
  obtain ⟨i,hi⟩ := TraceP.least_exists
    (split_at_code P B C E (V.const D) (V.const Z) (Num.const s) (Num.const r) (Num.const a)
      (Num.const b) (Num.norm (V.root M))) exists_split
  have e : firstSplit P B C E D Z s r a b = i :=
    pick_spec hi (fun _ h => anti (TraceP.Least.le h hi.1) (TraceP.Least.le hi h.1))
  exact e.symm ▸ hi

def collectors (P : RawPlan M) (B C E D Z : M.obj) (s r v i : N M) :=
  tab (lo v) (fun j => firstSplit P B C E D Z s r (look v i) (look v j))

theorem collectors_code (P : RawPlan M) (B C E : M.obj)
    {D Z : Γ → M.obj} {s r v i : Γ → N M} (dD : V A D) (dZ : V A Z)
    (ds : Num A s) (dr : Num A r) (dv : Num A v) (di : Num A i) :
    Num A (fun x => collectors P B C E (D x) (Z x) (s x) (r x) (v x) (i x)) :=
  dv.lo.tab (first_split_code P B C E dD.up dZ.up ds.up dr.up (dv.up.look di.up)
    (dv.up.look (Num.norm (V.last A))))

theorem collectors_read {P : RawPlan M} {B C E D Z : M.obj} {s r v i j : N M} (h : j < lo v) :
    look (collectors P B C E D Z s r v i) j = firstSplit P B C E D Z s r (look v i) (look v j) :=
  look_tab (a:=fun j => firstSplit P B C E D Z s r (look v i) (look v j))
    (graph_exists (first_split_code P B C E (V.const D) (V.const Z) (Num.const s) (Num.const r)
      (Num.const (look v i)) ((Num.const v).look (Num.norm (V.root M))))) h

def collected (P : RawPlan M) (B C E D Z : M.obj) (s r v n : N M) :=
  iter (tab 0 (fun _ => (0 : N M))) (fun i z => append z (collectors P B C E D Z s r v i)) n

theorem collected_code (P : RawPlan M) (B C E : M.obj)
    {D Z : Γ → M.obj} {s r v n : Γ → N M} (dD : V A D) (dZ : V A Z)
    (ds : Num A s) (dr : Num A r) (dv : Num A v) (dn : Num A n) :
    Num A (fun x => collected P B C E (D x) (Z x) (s x) (r x) (v x) (n x)) :=
  Num.iter (s:=fun x i z => append z (collectors P B C E (D x) (Z x) (s x) (r x) (v x) i))
    (Num.const (tab 0 (fun _ => (0 : N M)))) dn (append_code (Num.norm (V.last A.up))
      (collectors_code P B C E dD.up.up dZ.up.up ds.up.up dr.up.up dv.up.up (Num.norm (V.last A)).up))

theorem collect_zero (P : RawPlan M) (B C E D Z : M.obj) (s r v : N M) :
    collected P B C E D Z s r v 0 = tab 0 (fun _ => (0 : N M)) := by
  unfold collected
  have code : Step (fun i z => append z (collectors P B C E D Z s r v i)) :=
    fun di dz => append_code dz (collectors_code P B C E (V.const D) (V.const Z) (Num.const s)
      (Num.const r) (Num.const v) di)
  exact iter_zero _ code

theorem collect_succ (P : RawPlan M) (B C E D Z : M.obj) (s r v i : N M) :
    collected P B C E D Z s r v (S i) =
      append (collected P B C E D Z s r v i) (collectors P B C E D Z s r v i) := by
  unfold collected
  have code : Step (fun i z => append z (collectors P B C E D Z s r v i)) :=
    fun di dz => append_code dz (collectors_code P B C E (V.const D) (V.const Z) (Num.const s)
      (Num.const r) (Num.const v) di)
  exact iter_succ _ code i

theorem collect_initial (P : RawPlan M) (B C E D Z : M.obj) (s r v : N M)
    {i n : N M} (h : i ≤ n) :
    Initial (collected P B C E D Z s r v i) (collected P B C E D Z s r v n) := by
  let F (n : N M) := i ≤ n → Initial (collected P B C E D Z s r v i) (collected P B C E D Z s r v n)
  have code : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let n := Num.norm (V.root M)
    exact ((Num.const i).le n).imp (initial_code (Num.const (collected P B C E D Z s r v i))
      (collected_code P B C E (V.const D) (V.const Z) (Num.const s) (Num.const r) (Num.const v) n))
  apply IU823FO.D.ind (r:=F) code _ _ n h
  · intro l
    rcases l with e|bad
    · rw [e]
      exact initial_refl _
    · exact (lt0 _ bad).elim
  · intro k ih k'
    rcases k' with e|lt
    · rw [e]
      exact initial_refl _
    · rw [collect_succ]
      exact initial_trans (ih (ltS.mp lt)) (append_left _ _)

theorem collect_read {P : RawPlan M} {B C E D Z : M.obj} {s r v i j : N M} (hi : i < lo v) (hj : j < lo v) :
    let x := collected P B C E D Z s r v (lo v)
    let pos := plus (lo (collected P B C E D Z s r v i)) j
    pos < lo x ∧ look x pos = firstSplit P B C E D Z s r (look v i) (look v j) := by
  let a := collected P B C E D Z s r v i
  let b := collectors P B C E D Z s r v i
  let pos := plus (lo a) j
  have c : lo b = lo v := lo_tab _ _
  have w : j < lo b := c.symm ▸ hj
  have ap : pos < lo (append a b) := (append_length a b).symm ▸ plus_strict_right (lo a) w
  have x : collected P B C E D Z s r v (S i) = append a b := collect_succ _ _ _ _ _ _ _ _ _ _
  have b : S i ≤ lo v := by
    rcases casesN (lo v) with z|⟨k,e⟩
    · exact (lt0 _ (z ▸ hi)).elim
    · rw [e] at hi ⊢
      rcases ltS.mp hi with h|h
      · exact .inl (congrArg S h)
      · exact le_of_lt (succ_lt_succ h)
  have pre := collect_initial P B C E D Z s r v b
  have z := x.symm ▸ ap
  exact ⟨tll z pre.1, (pre.2 pos z).trans (by rw [x,append_read_right _ _ w,collectors_read hj])⟩

/-- One actual finite lower word distinguishes all unequal original
    actual upper classes in an arbitrary model-finite code of upper
    neighbors. Pair witnesses share one internal roster and are not
    separately chosen using external finiteness or ambient Choice. -/
theorem chosen_upper_neighbors_separated {P : RawPlan M} {L C E Q W T A₀ G K M' B F' S Y p D Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (plane : IU4102.val T (rank P.I r) Z) (v : N M) :
    ∃ n w, Word (Alphabet P B C E D s) n w ∧
      ∀ i j : N M, i < lo v → j < lo v →
        ActualRoot P B C E D r (look v i) ≠ ActualRoot P B C E D r (look v j) →
        ∃ k : N M, k < n ∧ actualRho P B C E D Z s r (look v i) (read M w k.v) ≠
          actualRho P B C E D Z s r (look v j) (read M w k.v) := by
  let x := collected P B C E D Z s r v (lo v)
  let w := wordAt P B C E D s x
  have a := word_at_spec P B C E D s x
  refine ⟨lo x,w,a.1,fun i j hi hj ne => ?_⟩
  let k := plus (lo (collected P B C E D Z s r v i)) j
  obtain ⟨z,eq⟩ := collect_read (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) (Z:=Z) (s:=s) (r:=r) hi hj
  have sx := (first_split_spec diagram tw lad ha dx sa ra sr plane ne).1
  refine ⟨k,z,?_⟩
  change actualRho P B C E D Z s r (look v i) (read M (wordAt P B C E D s x) k.v) ≠
    actualRho P B C E D Z s r (look v j) (read M (wordAt P B C E D s x) k.v)
  rw [a.2 k.v z,asN_v,eq]
  exact sx

end IU4101UpperSeparationWord
