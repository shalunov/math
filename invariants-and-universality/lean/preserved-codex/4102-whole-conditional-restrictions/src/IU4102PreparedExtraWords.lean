import IU4102PreparedExtraAlphabet
import IU4102RestrictedPlacement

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

open IU4101OrderedNumericWords IU4101UpperFieldRoster

def pairedName (s : Setting M) (H d t : M.obj) (u z a : N M) :=
  pick 0 (Machine.Smallest (LetterMatch s H d t u z a))

theorem paired_name_code (H d t : M.obj) (u z : N M) {a : Γ → N M} (da : Num A a) :
    Num A (fun γ => pairedName s H d t u z (a γ)) := by
  unfold pairedName Machine.Smallest
  apply Num.pick
  let j := Num.norm (V.last A)
  apply D.and (profile_code s H d t u z da.up j)
  apply D.allN
  let l := Num.norm (V.last A.up)
  exact (l.lt j.up).imp (profile_code s H d t u z da.up.up l).neg

theorem paired_name_spec (ok : ∃ b, LetterMatch s H d t u z a b) :
    LetterMatch s H d t u z a (pairedName s H d t u z a) := by
  obtain ⟨j,g⟩ := Machine.least
    (profile_code s H d t u z (Num.const a) (Num.norm (V.root M))) ok
  unfold pairedName
  rw [pick_spec g (fun _ e => Machine.Smallest.eq e g)]
  exact g.1

def pairedWord (s : Setting M) (H d t : M.obj) (u z a : N M) :=
  tab (lo a) (fun j => pairedName s H d t u z (look a j))

theorem paired_word_code (H d t : M.obj) (u z : N M) {a : Γ → N M} (da : Num A a) :
    Num A (fun γ => pairedWord s H d t u z (a γ)) := by
  exact da.lo.tab (show FnV A (fun γ j => pairedName s H d t u z (look (a γ) j)) from
    paired_name_code s H d t u z (da.up.look (Num.norm (V.last A))))

theorem extra_word (ok : Over s (extraAlphabet s h d t k i) d i a)
    (test : Cross s.P s.B s.C s.E t t (rankIndex s.P i) b
      (pairedWord s (shared (bookOf s h) d t k) d t (rankIndex s.P k) (rankIndex s.P i) a)) :
    WordMatch s (shared (bookOf s h) d t k) d t (rankIndex s.P k) (rankIndex s.P i) a b := by
  let H := shared (bookOf s h) d t k
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  have len : lo a = lo b := (lo_tab _ _).symm.trans test.1.symm
  refine ⟨len,fun j hj => ?_⟩
  have eq := test.2 j (len ▸ hj)
  have ins : Inside (fun l => pairedName s H d t u z (look a l)) :=
    graph_exists (paired_name_code s H d t u z ((Num.const a).look (Num.norm (V.root M))))
  unfold pairedWord at eq
  rw [look_tab ins hj] at eq
  unfold LetterMatch
  rw [alias_eq s _ eq]
  exact paired_name_spec s ((extra_letter s h d t k i _).mp (ok j hj))

theorem over_part (ok : Over s H d i a)
    (sub : ∀ x, Hits b x → Hits a x) : Over s H d i b := by
  intro u hu
  obtain ⟨p,hp,eq⟩ := sub _ ⟨u,hu,rfl⟩
  exact eq ▸ ok p hp

theorem over_prefix (ok : Over s H d i (physicalWord s.P a)) (hl : l ≤ lo (triples a)) :
    Over s H d i (wordPrefix s.P a l) := by
  let F := fun j => Over s H d i (wordPrefix s.P a j)
  have dc : TestCode F := fun j => over_code s H d i (word_prefix_code s.P (Num.const a) j)
  refine descend dc ?_ ok hl
  intro k _ e
  unfold F at e
  rw [word_prefix_succ] at e
  exact over_part s e fun _ p => hits_left _ (older_snoc _ p)

theorem over_main (ok : Over s H d i (physicalWord s.P a)) : Over s H d i (main a) := by
  have h := over_prefix s ok (zle _)
  rw [word_prefix_zero,initialWord] at h
  split at h
  · exact h
  exact over_part s h fun _ p => hits_right _ p

theorem over_field (ok : Over s H d i (physicalWord s.P a)) (hl : l < lo (triples a)) :
    Over s H d i (hi (hi (oldTriple a l))) := by
  have h := over_prefix s ok (Sle.mpr hl)
  rw [word_prefix_succ] at h
  exact over_part s h fun _ p => hits_right _ p

#print axioms extra_word
#print axioms over_main
#print axioms over_field
end IU4102PreparedSplit
