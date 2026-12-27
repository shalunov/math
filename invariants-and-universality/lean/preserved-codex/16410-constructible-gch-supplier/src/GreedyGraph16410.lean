import GreedyCode16410
import GreedyExtend16410
/-! Read back the exact graph of the rule table and the resulting
enumeration order, including closure under every applicable rule. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

abbrev Literal (M : ZFCModel.{0}) := ∀ i j : Nat,
  Test M (fun e => M.Ordinal (e i).val ∧ (e j).val=L M (e i).val)

def ExactTable (M : ZFCModel.{0}) (ts : List (Rule M)) (U T : Obj M) :=
  ∀ p, mem M p T ↔ Entry M ts U p

theorem test_entry (M : ZFCModel.{0}) (ts : List (Rule M)) (u p : Nat) :
    Test M (fun s => Entry M ts (s u) (s p)) := by
  unfold Entry
  repeat first | apply code_test | apply Test.atom | apply Test.ordered | apply Test.both | apply Test.some

theorem exact_table (U : Obj M) (ts : List (Rule M)) : ∃ T, ExactTable M ts U T := by
  obtain ⟨B,_,h⟩ := table U ts
  obtain ⟨p,t⟩ := test_entry M ts 1 0
  obtain ⟨T,b⟩ := obj_separation p (fun _ => U) B
  refine ⟨T,fun z => ?_⟩
  have e : p.holds (mem M) (push z (fun _ => U)) ↔ Entry M ts U z := t _
  rw [b,e]
  refine ⟨And.right,fun l => ⟨?_,l⟩⟩
  obtain ⟨i,x,y,a,c,d,g,j,k,m,u,rfl,rfl,rfl⟩ := l
  exact h i x y a g j k m u

variable {ts : List (Rule M)}
theorem ExactTable.functional (t : ExactTable M ts U T) : Functional M T := by
  have read {i x y z} (h : Derive M T i x y z) : Coded M ts i x y z := by
    obtain ⟨u,v,w,a,c,l,_,_,_,_,q,rfl,rfl,b⟩ := (t _).mp h
    obtain ⟨j,rfl⟩ := hit_unique b
    obtain ⟨rfl,k⟩ := hit_unique j
    obtain ⟨rfl,rfl⟩ := hit_unique k
    exact q
  exact fun _ _ _ _ _ p q => code_uniq (read p) (read q)

def Covers (M : ZFCModel.{0}) (ts : List (Rule M)) (U I A : Obj M) :=
  M.sub I.val A.val ∧ ∀ t ∈ ts, ∀ x y z : Obj M,
    mem M x A → mem M y A → mem M z U → t.call x y z → mem M z A

theorem AllRuns.covers (h : AllRuns M U I T A r)
    (t : ExactTable M ts U T) (o : M.Ordinal I.val) (u : M.sub I.val U.val)
    (wi : M.sub M.omega I.val) : Covers M ts U I A := by
  have k := h.run o t.functional
  obtain ⟨b,e⟩ := greedy_closed (T := T) (U := U) k.1 o (by
    intro z m
    obtain ⟨D,s,g,w⟩ := k.extend m
    exact m.2.1 (h.subset g w))
  refine ⟨fun x m => b ⟨x,inL_down I.2 m⟩ m (u x m),?_⟩
  intro op f x y z a c d q
  obtain ⟨i,n,l⟩ := code_exists f q
  exact e i x y z (wi _ n) a c d
    ((t _).mpr ⟨i,x,y,z,_,_,u _ (wi _ n),k.inside a,k.inside c,d,l,rfl,rfl,rfl⟩)

def Search (M : ZFCModel.{0}) (ts : List (Rule M)) (a j r : Obj M) :=
  ∃ U I T A V w, (M.Ordinal j.val ∧ U.val=L M j.val) ∧
    (M.Ordinal a.val ∧ V.val=L M a.val) ∧ w.val=M.omega ∧
    (∀ i, mem M i I ↔ mem M i a ∨ mem M i w) ∧
    ExactTable M ts U T ∧ AllRuns M U I T A r ∧ ∀ x, mem M x V → mem M x A

theorem test_search (lit : Literal M) (ts : List (Rule M)) (a j r : Nat) :
    Test M (fun s => Search M ts (s a) (s j) (s r)) := by
  unfold Search ExactTable AllRuns
  repeat first | apply lit | apply Small.omega_test | apply test_entry | apply test_run | apply Test.atom | apply Test.atp | apply Test.both | apply Test.either | apply Test.iff | apply Test.imp | apply Test.every | apply Test.some

end IU16410.Construct.GreedyOrder
