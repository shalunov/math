import IU4102PreparedExtraParent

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

theorem profile_code (H d t : M.obj) (u z : N M) {a b : Γ → N M}
    (da : Num A a) (db : Num A b) : D A (fun y => LetterMatch s H d t u z (a y) (b y)) := by
  let f := alias_for_code s.P s.B s.C s.E (V.const d) (Num.const u) (Num.const z) da
  let g := alias_for_code s.P s.B s.C s.E (V.const t) (Num.const u) (Num.const z) db
  apply ((tag_code f).eq (tag_code g)).and
  apply D.all
  let x := V.last A
  exact (x.mem (V.const H)).imp ((rho_code s.P s.B s.C s.E (V.const d) (V.const _) x
    (Num.const u) (Num.const z) f.up).eq (rho_code s.P s.B s.C s.E (V.const t) (V.const _) x
    (Num.const u) (Num.const z) g.up))

open IU4101SuccessorRenderPrimitives IU4101SuccessorDigitBorel in
theorem alias_eq (u : N M) (eq : symbolAt s.P s.B s.C s.E d z a = symbolAt s.P s.B s.C s.E d z b) :
    aliasFor s.P s.B s.C s.E d u z a = aliasFor s.P s.B s.C s.E d u z b := by
  simp only [aliasFor,letterAlias,qualify,aliasInput,IU4101UpperRenderedWord.packet,
    IU4101RenderedRestrictionWords.datum,Good,IU4101SuccessorDigitBorel.lower,upper,vertex,sRank,rRank,lo_cp,hi_cp,eq]

def HasMate (s : Setting M) (H d t : M.obj) (u z : N M) (x : M.obj) :=
  ∃ a b, x = symbolAt s.P s.B s.C s.E d z a ∧ LetterMatch s H d t u z a b

theorem has_mate_code (H d t : M.obj) (u z : N M) {x : Γ → M.obj} (dx : V A x) :
    D A (fun γ => HasMate s H d t u z (x γ)) := by
  apply D.exN
  apply D.exN
  let a := (Num.norm (V.last A)).up
  let b := Num.norm (V.last A.up)
  exact (dx.up.up.eq (symbol_at_code s.P s.B s.C s.E (V.const d) (Num.const z) a)).and
    (profile_code s H d t u z a b)

/-- The subalphabet of upper letters whose tag and function on the common
lower symbols occur on the other side. -/
def extraAlphabet (s : Setting M) (h : Batch M) (d t k i : M.obj) :=
  IU311Internal.cut M (alphabet (bookOf s h) d i)
    (HasMate s (shared (bookOf s h) d t k) d t (rankIndex s.P k) (rankIndex s.P i))

theorem extra_sub (d t k i : M.obj) :
    M.sub (extraAlphabet s h d t k i) (alphabet (bookOf s h) d i) :=
  fun _ hx => ((IU311Internal.mem_cut _ (has_mate_code s _ _ _ _ _ (V.root M)) _).mp hx).1

theorem extra_letter (d t k i : M.obj) (a : N M) :
    M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P i) a) (extraAlphabet s h d t k i) ↔
      ∃ b, LetterMatch s (shared (bookOf s h) d t k) d t (rankIndex s.P k) (rankIndex s.P i) a b := by
  rw [extraAlphabet,IU311Internal.mem_cut _ (has_mate_code s _ _ _ _ _ (V.root M))]
  constructor
  · rintro ⟨_,u,b,eq,ok⟩
    refine ⟨b,?_⟩
    unfold LetterMatch
    rw [alias_eq s _ eq]
    exact ok
  rintro ⟨b,ab⟩
  exact ⟨(alphabet_members _ _ _ _ _ _ _).mpr ⟨a,rfl⟩,a,b,rfl,ab⟩

#print axioms extra_letter
end IU4102PreparedSplit
