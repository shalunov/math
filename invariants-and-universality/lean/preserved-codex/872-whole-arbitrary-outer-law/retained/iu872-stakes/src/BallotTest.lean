import BallotName

/-! The stage arguments are a bit position, a proposed value and a
suffix width. The stage graph itself, including the tally and comparison,
belongs to the same oracle recursion class. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o d' p : V} {f r : h.BR o}

def brEqual (u v : h.BR o) : h.BR o :=
  let z := BR.Z h o
  let d := h.brMinus o
  (d.comp (u.pair v)).test ((d.comp (v.pair u)).test ((BR.S h o).comp z) z) z

theorem br_test_iff (e x y : h.BR o) (a b : BN M) :
    e.test x y a = b ↔ (e a = Z ∧ x a = b) ∨ (e a ≠ Z ∧ y a = b) := by
  rcases h.bcases (e a) with h0|⟨k,hk⟩
  · rw [BR.test_z h0,h0]
    simp
  · rw [BR.test_s hk,hk]
    simp

theorem br_equal (u v : h.BR o) (j : BN M) :
    h.brEqual u v j ≠ Z ↔ u j = v j := by
  by_cases a : u j = v j
  · have z : h.brMinus o (h.bp (v j) (v j)) = Z :=
      Classical.byContradiction fun ne => h.nonmem_self ((h.br_compare _ _).mp ne)
    simp only [brEqual,ne_eq,h.br_test_iff,BR.comp_app,BR.pair_app,BR.z,BR.s,a,z]
    simp
  · have lt : v j ≺ u j ∨ u j ≺ v j := by
      rcases h.st_lt_or (v j) (u j) with e|e
      · exact .inl e
      · exact .inr ((h.st_lt_or _ _).resolve_right fun w => a (h.st_antisymm e w))
    simp only [brEqual,ne_eq,h.br_test_iff,BR.comp_app,BR.pair_app,BR.z,BR.s]
    rcases lt with l|l
    · simp [a,(h.br_compare (o:=o) _ _).mpr l]
    · simp [a,(h.br_compare (o:=o) _ _).mpr l]

def brMark (ho : M.E o h.tape) (f r : h.BR o) (a : BN M) : h.BR o :=
  let l := BR.L h o
  let j := BR.R h o
  let width := j.comp (j.comp l)
  let size := (h.brPlus o).comp ((h.brK o a).pair width)
  let name := (h.brName (h.weave ho f)).comp (j.pair size)
  let output := r.comp (name.pair (l.comp l))
  h.brEqual output ((BR.S h o).comp (l.comp (j.comp l)))

theorem br_mark (ho : M.E o h.tape) (f r : h.BR o) (a i b k j : BN M) :
    h.brMark ho f r a (h.bp (h.bp i (h.bp b k)) j) ≠ Z ↔
      r (h.bp (h.brName (h.weave ho f) (h.bp j (a ⊞ k))) i) = S b := by
  unfold brMark
  rw [h.br_equal]
  simp only [BR.comp_app,BR.pair_app,BR.r,BR.l,h.brK_app,h.br_plus,BR.s]

def brCount (ho : M.E o h.tape) (f r : h.BR o) (a : BN M) : h.BR o :=
  let w := (h.brPow o).comp ((BR.R h o).comp (BR.R h o))
  (h.brMark ho f r a).tally.comp ((BR.I h o).pair w)

def brVote (ho : M.E o h.tape) (f r : h.BR o) (a : BN M) : h.BR o :=
  let w := (h.brPow o).comp ((BR.R h o).comp (BR.R h o))
  let t := (h.brTwice o).comp (h.brCount ho f r a)
  let test := (h.brMinus o).comp (t.pair w)
  let result := (BR.S h o).comp ((BR.L h o).comp (BR.R h o))
  test.test (BR.Z h o) result

def Enough (ho : M.E o h.tape) (f r : h.BR o) (a i b k : BN M) :=
  h.brPow o k ≺ D₂ ((h.brMark ho f r a).tally (h.bp (h.bp i (h.bp b k)) (h.brPow o k)))

theorem br_vote (ho : M.E o h.tape) (f r : h.BR o) (a i b k j : BN M) :
    h.brVote ho f r a (h.bp i (h.bp b k)) = S j ↔ h.Enough ho f r a i b k ∧ b = j := by
  unfold brVote
  rw [h.br_test_iff]
  simp only [brCount,BR.comp_app,BR.pair_app,BR.ii,BR.r,BR.l,BR.z,BR.s,h.br_double,
    h.bz_ne,and_false,false_or,h.br_compare,h.bs_eq]
  rfl

def Approved (o r m p i b : V) :=
  ∃ x y s, M.E x h.tape ∧ M.Sub p x ∧ M.E y h.tape ∧ M.Flattens o x y ∧
    h.BCode (BR.read h o).g y m s ∧ h.BHit r s i b

theorem mark_iff (ho : M.E o h.tape) (r : h.BR o) (i b : BN M)
    (sp : h.Spells o d' a f) (fd : M.IsFun d' a.val M.two)
    (fp : M.IsFun p (a ⊞ k).val M.two) (wp : h.WordAt f j (a ⊞ k) p) :
    h.Approved o r.g (a ⊞ k).val p i.val b.val ↔
      h.brMark ho f r a (h.bp (h.bp i (h.bp b k)) j) ≠ Z := by
  obtain ⟨x,hx,pt,_⟩ := h.spell_tape sp fd j
  have px : M.Sub p x := by
    intro t ht
    obtain ⟨l,v,hl,_,rfl⟩ := fp.1 _ ht
    let u : BN M := ⟨l,(h.nat_props (a ⊞ k).property).1 _ hl⟩
    exact h.app_unique fp (wp u hl) (show M.App p l v from ht) ▸ pt u
  obtain ⟨y,hy,flat⟩ := h.join_tapes ho hx
  have yp := h.weave_prints ho pt flat
  rw [h.br_mark,← h.bhit_bn]
  constructor
  · rintro ⟨u,v,s,hu,pu,_,go,code,hit⟩
    have same := h.use_same_join (a ⊞ k).property go flat (h.use_prefix_same hu hx fp pu px)
    exact h.name_value _ _ _ yp (h.bcode_same code same) ▸ hit
  · intro hit
    obtain ⟨s,code⟩ := h.bcode_exists o hy (a ⊞ k).property
    obtain rfl := h.name_value _ _ _ yp code
    exact ⟨x,y,_,hx,px,hy,flat,code,hit⟩

end
end IU872.ZF.Ops.Model

