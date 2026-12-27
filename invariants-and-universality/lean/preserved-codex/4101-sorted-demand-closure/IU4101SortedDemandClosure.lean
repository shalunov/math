import IU4101AllDemandAncestors
import IU4101DepthSort

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101ActualAddressDepth IU4101LimitLocation IU4101LimitMarkerDigits
open IU4101OrdinalAlphabet IU4101PhysicalConeAction IU4101SubtreeWordSwap IU4101ConeSupport
open IU4101PhysicalPacketRoster IU4101TwoSortStage IU4101RequestedAncestors IU4101AllDemandAncestors
open IU4101NumericBorel IU4101DepthSort IU4101OrderedNumericWords IU4101FinitePermutation IU4102.Native Classical
noncomputable section
namespace IU4101SortedDemandClosure
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 140000000
set_option maxRecDepth 28000

def unionLines (P : RawPlan M) (L W : M.obj) (w n : N M) :=
  iter (tab 0 (fun _ => 0)) (fun j t => append t (line P L W (look w j))) n

theorem next_code (P : RawPlan M) (L W : M.obj) {w j t : Γ → N M}
    (dw : Num A w) (dj : Num A j) (dt : Num A t) :
    Num A (fun x => append (t x) (line P L W (look (w x) (j x)))) :=
  append_code dt (line_code P L W (dw.look dj))

theorem lines_code (P : RawPlan M) (L W : M.obj) {w n : Γ → N M} (dw : Num A w) (dn : Num A n) :
    Num A (fun x => unionLines P L W (w x) (n x)) :=
  Num.iter (s:=fun x j t => append t (line P L W (look (w x) j))) (Num.const _)
    dn (next_code P L W dw.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem lines_zero (P : RawPlan M) (L W : M.obj) (w : N M) :
    unionLines P L W w 0 = tab 0 (fun _ => 0) :=
  iter_zero _ (fun di dt => next_code P L W (Num.const w) di dt)

theorem lines_succ (P : RawPlan M) (L W : M.obj) (w n : N M) :
    unionLines P L W w (S n) = append (unionLines P L W w n) (line P L W (look w n)) :=
  iter_succ _ (fun di dt => next_code P L W (Num.const w) di dt) _

theorem union_lines_members (P : RawPlan M) (L W : M.obj) (w n a : N M) :
    Member (unionLines P L W w n) a ↔
      ∃ j : N M, j < n ∧ Member (line P L W (look w j)) a := by
  let F := fun m : N M => Member (unionLines P L W w m) a ↔
    ∃ j : N M, j < m ∧ Member (line P L W (look w j)) a
  let m := Num.norm (V.root M)
  let j := Num.norm (V.last (base M))
  let left := member_code (lines_code P L W (Num.const w) m) (Num.const a)
  let right := IU823FO.D.exN (r:=fun t j => j < asN M t ∧ Member (line P L W (look w j)) a)
    ((j.lt m.up).and (member_code (line_code P L W ((Num.const w).look j)) (Num.const a)))
  have df : IU823FO.D (base M) (fun t => F (asN M t)) :=
    ((left.imp right).and (right.imp left)).congr (fun _ => iff_def.symm)
  have ini : F 0 := by
    unfold F
    rw [lines_zero]
    refine ⟨fun ⟨i,iz,_⟩ => ?_,fun ⟨i,iz,_⟩ => (lt0 _ iz).elim⟩
    rw [lo_tab] at iz
    exact (lt0 _ iz).elim
  have step (m : N M) (hm : F m) : F (S m) := by
    unfold F at *
    rw [lines_succ,append_members,hm]
    refine ⟨?_,?_⟩
    · rintro (⟨i,im,a⟩|g)
      · exact ⟨i,IU823FO.trans im (next m),a⟩
      · exact ⟨m,next m,g⟩
    · rintro ⟨j,jm,a⟩
      rcases ltS.mp jm with rfl|e
      · exact .inr a
      · exact .inl ⟨j,e,a⟩
  exact df.ind ini step n

def key (P : RawPlan M) (L : M.obj) (v : N M) := depth P.a L (rank P.I (lo v))

theorem key_code (P : RawPlan M) (L : M.obj) : MapCode (key P L) :=
  fun d => depth_code P.a L (rank_code (V.const P.I) d.lo)

def closedWord (P : RawPlan M) (L W : M.obj) (w : N M) :=
  sort (key P L) (unionLines P L W w (lo w))

theorem closed_members (P : RawPlan M) (L W : M.obj) (w a : N M) :
    Member (closedWord P L W w) a ↔
      ∃ j : N M, j < lo w ∧ Member (line P L W (look w j)) a :=
  ((actual_sorted_roster (key_code P L) (unionLines P L W w (lo w))).2 a).trans
    (union_lines_members P L W w (lo w) a)

/-- Every valid finite target-demand word yields an actual finite
ancestor-closed target roster, ordered so that every proper ancestor
has been visited before the later slot. Repeated requests do not
change slot semantics and can subsequently be deduplicated. -/
theorem actual_sorted_closure {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {w : N M}
    (typed : ∀ j : N M, j < lo w → active P (lo (look w j))) :
    let s := closedWord P L W w
    (∀ a : N M, Member w a → Member s a) ∧
    (∀ i : N M, i < lo s → active P (lo (look s i))) ∧
    ∀ i : N M, i < lo s →
      ∀ u : M.obj, M.mem u P.a → ∀ (n h b : N M), active P h →
        IU4102.rel L u n.v (rank P.I h) →
        DescendsThrough L W u (rank P.I h) n b (rank P.I (lo (look s i))) (hi (look s i)) →
        look s i = cp h b ∨ ∃ j : N M, j < i ∧ look s j = cp h b := by
  intro s
  have sorts : Sorted (key P L) s := (actual_sorted_roster (key_code P L)
    (unionLines P L W w (lo w))).1
  refine ⟨?_,?_,?_⟩
  · rintro a ⟨i,iw,rfl⟩
    refine (closed_members P L W w _).mpr ⟨i,iw,?_⟩
    unfold line
    exact (snoc_member _ _ _).mpr (.inr rfl)
  · intro i is
    obtain ⟨j,jw,l,lt,el⟩ := (closed_members P L W w _).mp ⟨i,is,rfl⟩
    exact (congrArg lo el) ▸ (line_entry trees (typed j jw) lt).1
  · intro i is u ua n h b ah atH d
    obtain ⟨j,jw,l,lt,el⟩ := (closed_members P L W w _).mp ⟨i,is,rfl⟩
    rcases descend_cases trees ua atH d with early|⟨a,e⟩
    · have d' := d
      rw [← el] at d'
      obtain ⟨r,rl,er⟩ := line_closed trees (typed j jw) lt ua ah atH d'
      obtain ⟨k,ks,ep⟩ := (closed_members P L W w _).mpr ⟨j,jw,r,rl,er⟩
      have lean : key P L (look s k) < key P L (look s i) := by
        unfold key
        rw [ep,lo_cp,depth_read trees ua atH]
        exact early
      refine .inr ⟨k,?_,ep⟩
      rcases IU823FO.total k i with (rfl|lt')|large
      · exact (nlt (refl _) lean).elim
      · exact lt'
      · exact (nlt (sorts _ _ large ks) lean).elim
    · have act := (line_entry trees (typed j jw) lt).1
      rw [el] at act
      have hh : lo (look s i) = h := N.ext (IU4103.unique P.index (a ▸ act) ah)
      exact .inl ((IU4101DenseMixed.pair_split _).symm.trans (by rw [hh,e]))

end IU4101SortedDemandClosure
