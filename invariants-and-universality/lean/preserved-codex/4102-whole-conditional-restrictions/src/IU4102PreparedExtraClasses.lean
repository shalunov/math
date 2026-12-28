import IU4102PreparedExtraCopy
import IU4102RestrictedExtra
import IU4102RestrictedFibre
import IU4102JointDoubleGap

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerOwnership IU4101ParentWordLift
open IU4101NumericBorel IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate
open IU4101TwoSortStage IU4101LimitActualPath Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j w p q : M.obj} {m n l r u z a b y y' : N M}

open IU4101CanonicalRawPoint

theorem extra_iff (act : Actual s h D₀) (e : Earlier s h d t k) (ia : M.mem i s.P.a)
    (ki : IU4102.succ k i) (one : ¬ Private (bookOf s h) d t k) :
    Over s (extraAlphabet s h d t k i) d i (hi (term (bookOf s h) d i m)) ↔
      ∃ n, Restricted s (shared (bookOf s h) d t k) d t k i m n :=
  ⟨extra_copy s h act e ia ki one,fun ⟨_,eq⟩ => restricted_over_extra s h ia ki one eq⟩

theorem extra_covered (ia : M.mem i s.P.a) (ki : IU4102.succ k i)
    (one : ¬ Private (bookOf s h) d t k) (all : ¬ LocalOnly s h d t k i) :
    extraAlphabet s h d t k i = alphabet (bookOf s h) d i := by
  apply M.ext
  intro x
  refine ⟨extra_sub s h d t k i x,fun hx => ?_⟩
  obtain ⟨l,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp hx
  obtain ⟨m,_,eq⟩ := put_code s ia ki 0 0 (single l) _ (empty_rows s d _)
  have word := (realize_code_fields s (full_ranks s ia ki d m) eq).2.1
  obtain ⟨n,r⟩ := Classical.byContradiction
    (p:=∃ n, Restricted s (shared (bookOf s h) d t k) d t k i m n) fun no => all ⟨m,no⟩
  have ok := restricted_over_extra s h ia ki one r
  have nv : ¬ IU4102.void i := fun z => z _ (IU4103.succMem ki)
  have nl : ¬ IU4102.lim i := fun z => z.2 ⟨_,ki⟩
  simp only [term,bookOf,lowerView,ite_eq_right nv,ite_eq_right nl,hi_cp] at ok
  have lt : (0 : N M) < lo (main (full s d i m)) := (word.1.trans (single_len l)).symm ▸ next 0
  have sym := word.2 0 lt
  rw [single_read] at sym
  exact sym ▸ over_main s (a:=full s d i m) ok 0 lt

theorem visible_extra (e : Earlier s h d t k) (ia : M.mem i s.P.a)
    (ki : IU4102.succ k i) (wk : M.mem w k) :
    ParentVisible s (extraAlphabet s h d t k i) d w i := by
  intro a
  have wa := s.trees.height.1 _ e.here _ wk
  obtain ⟨we,uw⟩ := rank_index_actual (P:=s.P) wa
  obtain ⟨ke,uk⟩ := rank_index_actual (P:=s.P) e.here
  obtain ⟨ie,ui⟩ := rank_index_actual (P:=s.P) ia
  rw [lift_successor s.trees.height uw uk ui (by rw [we,ke]; exact .inl wk) (by rwa [ke,ie])]
  exact extra_marker s h ia ki (visible_shared s h e wk a)

theorem extra_classes (act : Actual s h D₀) (e : Earlier s h d t k)
    (ja : M.mem j s.P.a) (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (one : ¬ Private (bookOf s h) d t k) :
    ProjectClasses s j (Restricted s (extraAlphabet s h d t k i) d d i j)
      (¬ Private (bookOf s h) d t k ∧ LocalOnly s h d t k i) := by
  have ia := s.trees.height.1 _ ja _ (IU4103.succMem ij)
  have sub := extra_sub s h d t k i
  refine ⟨restricted_code s _ _ _ _ _,restricted_refl s e.left ja ij _,
    restricted_symm s,restricted_trans s h sub,?_,restricted_fresh s ja ij _ _,?_,?_⟩
  · intro m n eq
    exact restricted_siblings s h act e.left ja ij sub (fun _ _ p =>
      visible_extra s h e ia ki (s.trees.doubleGap s.P.H s.zero s.allocation ki ij ja p)) eq
  · intro no m n eq
    rw [extra_covered s h ia ki one (fun loc => no ⟨one,loc⟩)] at eq
    exact (whole_unique s h act e.left ja ij).mp eq
  exact fun flag => restricted_many s h e.left ja ij sub (hidden_extra s h act e ia ki one flag.2)

#print axioms extra_iff
#print axioms extra_covered
#print axioms visible_extra
#print axioms extra_classes
end IU4102PreparedSplit
