import IU4102PreparedSplitPair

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

/-- The letters of the word all lie in the specified lower alphabet. -/
def Over (s : Setting M) (H d k : M.obj) (U : N M) : Prop :=
  ∀ j : N M, j < lo U → M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P k) (look U j)) H

/-- Equality of the actual ordered restrictions on every internally finite
word over H. The two encodings of a test word can use different indices. -/
def Restricted (s : Setting M) (H d t k i : M.obj) (m n : N M) : Prop :=
  ∀ U V', Over s H d k U → Cross s.P s.B s.C s.E d t (rankIndex s.P k) U V' →
    trial s d i m U = trial s t i n V'

theorem over_code (H d k : M.obj) {u : Γ → N M} (du : Num A u) :
    D A (fun γ => Over s H d k (u γ)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt du.up.lo).imp ((symbol_at_code s.P s.B s.C s.E (V.const d)
    (Num.const (rankIndex s.P k)) (du.up.look j)).mem (V.const H))

theorem trial_code (d i : M.obj) {a u : Γ → N M} (da : Num A a) (du : Num A u) :
    Num A (fun γ => trial s d i (a γ) (u γ)) :=
  restriction_code s.P s.T s.B s.C s.E (V.const d) (with_tests_code
    (all_packet_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const i) da) du)

theorem restricted_code (H d t k i : M.obj) {a b : Γ → N M} (da : Num A a) (db : Num A b) :
    D A (fun γ => Restricted s H d t k i (a γ) (b γ)) := by
  apply D.allN
  apply D.allN
  let u := (Num.norm (V.last A)).up
  let v := Num.norm (V.last A.up)
  exact (over_code s H d k u).imp ((cross_code s.P s.B s.C s.E d t
    (Num.const (rankIndex s.P k)) u v).imp
    ((trial_code s d i da.up.up u).eq (trial_code s t i db.up.up v)))

theorem over_alphabet (d k : M.obj) (U : N M) :
    Over s (alphabet (bookOf s h) d k) d k U :=
  fun _ _ => (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩

theorem over_cross (test : Cross s.P s.B s.C s.E d t (rankIndex s.P k) U V') :
    Over s (shared (bookOf s h) d t k) d k U := by
  intro j hj
  exact (shared_iff _ _ _ _ _).mpr ⟨over_alphabet s h d k U j hj,
    (test.2 j hj).symm ▸ over_alphabet s h t k V' j (test.1 ▸ hj)⟩

theorem over_copy (sub : M.sub H (alphabet (bookOf s h) t k)) (ok : Over s H d k U) :
    ∃ V', Cross s.P s.B s.C s.E d t (rankIndex s.P k) U V' :=
  copy_word s (fun j hj => sub _ (ok j hj))

theorem restricted_refl (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (H : M.obj) (m : N M) : Restricted s H d d k i m m :=
  fun _ _ _ test => trial_alias s hd ia pr test m

theorem restricted_symm (eq : Restricted s H d t k i m n) : Restricted s H t d k i n m := by
  intro V' U ok test
  exact (eq U V' (fun j hj => (test.2 j (test.1.symm ▸ hj)) ▸
    ok j (test.1.symm ▸ hj)) (IU4101Lock.cross_reverse test)).symm

theorem restricted_trans (sub : M.sub H (alphabet (bookOf s h) t k))
    (a : Restricted s H d t k i m n) (b : Restricted s H t x k i n l) :
    Restricted s H d x k i m l := by
  intro U W ok ux
  obtain ⟨V',uv⟩ := over_copy s h sub ok
  have yes : Over s H t k V' := fun j hj =>
    (uv.2 j (uv.1.symm ▸ hj)) ▸ ok j (uv.1.symm ▸ hj)
  exact (a U V' ok uv).trans (b V' W yes (cross_chain (IU4101Lock.cross_reverse uv) ux))

theorem restricted_iff_tests (d t k i : M.obj) (m n : N M) :
    Restricted s (shared (bookOf s h) d t k) d t k i m n ↔
    ∀ U V', Cross s.P s.B s.C s.E d t (rankIndex s.P k) U V' →
      trial s d i m U = trial s t i n V' :=
  ⟨fun eq U V' test => eq U V' (over_cross s h test) test,fun eq U V' _ => eq U V'⟩

theorem restricted_answer (eq : Restricted s H d t k i m n)
    (ok : Over s H d k (hi (term (bookOf s h) d k l)))
    (match' : SameView (bookOf s h) d t k l r) :
    answer s h d k i m l = answer s h t k i n r := by
  have ans := eq _ _ ok (show Cross s.P s.B s.C s.E d t (rankIndex s.P k)
    (hi (term (bookOf s h) d k l)) (hi (term (bookOf s h) t k r)) from match'.2)
  unfold answer
  dsimp only
  unfold trial full at ans
  rw [match'.1,ans]

theorem restricted_lookups (eq : Restricted s (shared (bookOf s h) d t k) d t k i m n) :
    lookups s h d t k i m n :=
  fun _ _ match' => restricted_answer s h eq (same_onShared _ match') match'

/-- With the lower alphabet intact the restriction determines the full
vertex, including all its parent data, even across two different inputs. -/
theorem whole_restricted (act : Actual s h D₀) (e : Earlier s h d t i)
    (pr : IU4102.succ k i) :
    Restricted s (alphabet (bookOf s h) d k) d t k i m n ↔ SameView (bookOf s h) d t i m n := by
  constructor
  · intro eq
    exact successor_reflection s h act e pr
      (fun _ _ match' => restricted_answer s h eq (over_alphabet s h _ _ _) match')
  intro view U V' _ test
  have a := retest (full_related s h e pr view) U V'
  apply restriction_cross a
  have rankEq := (full_ranks s e.here pr d m).1
  simp only [withTests,tests,sRank,lo_cp,hi_cp]
  unfold sRank at rankEq
  rw [rankEq]
  exact test

theorem whole_unique (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) :
    Restricted s (alphabet (bookOf s h) d k) d d k i m n ↔ m = n := by
  rw [whole_restricted s h act (earlier s h act hd hd ia (fun _ _ => rfl)) pr]
  exact ⟨self_view s h act hd ia,fun eq => eq ▸ ⟨rfl,rfl,fun _ _ => rfl⟩⟩

theorem singleton_unique (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (one : ¬ Private (bookOf s h) d t k) :
    Restricted s (shared (bookOf s h) d t k) d d k i m n ↔ m = n := by
  have whole : shared (bookOf s h) d t k = alphabet (bookOf s h) d k :=
    M.ext _ _ fun x => (shared_iff _ _ _ _ _).trans
      ⟨And.left,fun hx => ⟨hx,Classical.byContradiction fun no => one ⟨x,hx,no⟩⟩⟩
  rw [whole]
  exact whole_unique s h act hd ia pr

#print axioms restricted_code
#print axioms restricted_trans
#print axioms restricted_iff_tests
#print axioms restricted_answer
#print axioms restricted_lookups
#print axioms whole_restricted
#print axioms whole_unique
#print axioms singleton_unique
end IU4102PreparedSplit
