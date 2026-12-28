import IU4102RestrictedIntrinsic

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

def wordSupport (s : Setting M) (d : M.obj) (u U : N M) :=
  IU311Internal.cut M (Alphabet s.P s.B s.C s.E d u) (Occurs s d u U)

theorem word_support (d : M.obj) (u U : N M) (x : M.obj) :
    M.mem x (wordSupport s d u U) ↔ Occurs s d u U x := by
  have dc : D (base M) (Occurs s d u U) := by
    apply D.exN
    let j := Num.norm (V.last (base M))
    exact (j.lt (Num.const (lo U))).and
      ((symbol_at_code s.P s.B s.C s.E (V.const d) (Num.const u)
        ((Num.const U).look j)).eq (V.root M).up)
  rw [wordSupport,IU311Internal.mem_cut _ dc]
  refine ⟨And.right,fun ok => ⟨?_,ok⟩⟩
  obtain ⟨j,_,rfl⟩ := ok
  exact (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩

theorem trial_support (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (test : Cross s.P s.B s.C s.E d t (rankIndex s.P k) U V') :
    trial s d i m U = trial s t i n V' ↔
      Restricted s (wordSupport s d (rankIndex s.P k) U) d t k i m n := by
  let u := rankIndex s.P k
  let H := wordSupport s d u U
  have on : Within s H d u U := fun j hj => (word_support s d u U _).mpr ⟨j,hj,rfl⟩
  refine ⟨fun eq => restricted_of_fields s ia pr ?_,fun g => g _ _ on test⟩
  have ka := s.trees.height.1 _ ia _ (IU4103.succMem pr)
  obtain ⟨kEq,au⟩ := rank_index_actual (P:=s.P) ka
  obtain ⟨iEq,az⟩ := rank_index_actual (P:=s.P) ia
  let R := fun x y => x = U ∧ y = V'
  refine read_restriction_match s (R:=R) au az (by rwa [kEq,iEq])
    (full_ranks s ia pr _ _) (full_ranks s ia pr _ _) ⟨U,V',rfl,rfl⟩ ?_ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨rfl,rfl⟩
    exact test
  · exact fun _ hx => ⟨U,V',⟨rfl,rfl⟩,(word_support s d u U _).mp hx⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact on
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨fun _ _ hit => (word_support s d u _ _).mp hit,
      fun _ _ hit => occurs_other (s:=s) test ((word_support s d u _ _).mp hit)⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact eq

theorem trial_subword (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (test : Cross s.P s.B s.C s.E d t (rankIndex s.P k) U V')
    (large : Cross s.P s.B s.C s.E d t (rankIndex s.P k) a b)
    (inc : ∀ x, Occurs s d (rankIndex s.P k) U x → Occurs s d (rankIndex s.P k) a x)
    (eq : trial s d i m a = trial s t i n b) : trial s d i m U = trial s t i n V' :=
  (trial_support s ia pr large).mp eq _ _
    (fun j hj => (word_support s d _ a _).mpr (inc _ ⟨j,hj,rfl⟩)) test

/-- A finite witness word over H separates the two actual upper records
on every longer test containing those letters, in arbitrary order and
allowing repetitions or letters outside H. -/
theorem restricted_witness (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (ne : ¬ Restricted s H d t k i m n) :
    ∃ U V', Over s H d k U ∧ Cross s.P s.B s.C s.E d t (rankIndex s.P k) U V' ∧
      ∀ a b, Cross s.P s.B s.C s.E d t (rankIndex s.P k) a b →
        (∀ x, Occurs s d (rankIndex s.P k) U x → Occurs s d (rankIndex s.P k) a x) →
        trial s d i m a ≠ trial s t i n b := by
  apply Classical.byContradiction
  intro no
  apply ne
  intro U V' on test
  apply Classical.byContradiction
  intro diff
  exact no ⟨U,V',on,test,fun _ _ large inc e => diff (trial_subword s ia pr test large inc e)⟩

#print axioms word_support
#print axioms trial_support
#print axioms trial_subword
#print axioms restricted_witness
end IU4102PreparedSplit
