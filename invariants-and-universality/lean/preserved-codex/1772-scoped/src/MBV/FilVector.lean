import MBV.TailRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- A roster for Boolean vectors. Each label is admissible on the part
of truth where no earlier label describes the same vector. -/
structure VectorBank (P I : Type u) [Preorder P] (b : Cardinal.{u}) where
  table : DeltaCount.Stage b → I → DeltaCount.Stage b → PosetRO P
  rows : ∀ j, Functional (table j)
  canonical : DeltaCount.Stage b → PosetRO P
  cover : ∀ F : I → DeltaCount.Stage b → PosetRO P, Functional F →
    ∃ pick : DeltaCount.Stage b → PosetRO P, (⨆ j, pick j) = ⊤ ∧
      (∀ j k, j ≠ k → Disjoint (pick j) (pick k)) ∧ (∀ j, pick j ≤ canonical j) ∧
      ∀ j i x, pick j ⊓ table j i x = pick j ⊓ F i x
  unique : ∀ j k (c : PosetRO P), c ≤ canonical j → c ≤ canonical k →
    (∀ i x, c ⊓ table j i x = c ⊓ table k i x) → j ≠ k → c = ⊥

variable {P I : Type u} [Preorder P] {b : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage b

/-- Give the padded table its least agreeing label locally, retaining
agreement on every coordinate throughout that same Boolean piece. -/
theorem vector_bank (hb : ℵ₀ ≤ b) (fb : FunctionBank P I V b) :
    Nonempty (VectorBank P I b) := by
  classical
  obtain ⟨M,size,valid,dense⟩ := fb
  obtain ⟨e⟩ := (Cardinal.le_def M V).mp (size.trans_eq (mk_ord_toType _).symm)
  obtain ⟨z⟩ : Nonempty V :=
    mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le hb).ne')
  let pad (_ : I) (x : V) : B := if x = z then ⊤ else ⊥
  let T : V → I → V → B := Function.extend e Subtype.val (fun _ => pad)
  have member (m : M) : T (e m) = m.val :=
    e.injective.extend_apply Subtype.val (fun _ => pad) m
  have rows (j : V) : Functional (T j) := by
    by_cases hj : ∃ m, e m = j
    · obtain ⟨m,rfl⟩ := hj
      rw [member]
      exact valid _ m.property
    · unfold T
      rw [Function.extend_apply' _ _ _ hj]
      refine ⟨fun i => top_unique (le_iSup_of_le z (by simp [pad])),?_⟩
      intro i x y ne
      rcases eq_or_ne x z with rfl|hn
      · simp [pad,Ne.symm ne]
      · simp [pad,hn]
  let agree (F : I → V → B) (j : V) :=
    ⨅ i, ⨅ x, (T j i x ⇨ F i x) ⊓ (F i x ⇨ T j i x)
  have test (F : I → V → B) (j : V) (c : B) :
      c ≤ agree F j ↔ ∀ i x, c ⊓ T j i x = c ⊓ F i x := by
    constructor
    · intro h i x
      have h' := (h.trans (iInf_le _ i)).trans (iInf_le _ x)
      exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (h'.trans inf_le_left)))
        (le_inf inf_le_left (le_himp_iff.mp (h'.trans inf_le_right)))
    · intro h
      exact le_iInf fun i => le_iInf fun x =>
        le_inf (le_himp_iff.mpr ((h i x).le.trans inf_le_right))
          (le_himp_iff.mpr ((h i x).ge.trans inf_le_right))
  have full (F : I → V → B) (hF : Functional F) : (⨆ j, agree F j) = ⊤ := by
    apply top_unique
    apply le_of_positive_dense
    intro p _
    obtain ⟨q,hq,g,hg,h⟩ := dense F hF p
    let m : M := ⟨g,hg⟩
    refine ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le (e m) ((test _ _ _).mpr ?_))⟩
    intro i x
    rw [member]
    exact (h i x).symm
  have transfer (F G : I → V → B) (j : V) (c : B)
      (eq : ∀ i x, c ⊓ F i x = c ⊓ G i x)
      (hc : c ≤ leastRead (agree F) j) : c ≤ leastRead (agree G) j := by
    have h := (test F j c).mp (hc.trans inf_le_left)
    refine le_inf ((test G j c).mpr (fun i x => (h i x).trans (eq i x))) ?_
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [inf_iSup_eq]
    apply iSup_le
    intro k
    have hk : c ⊓ agree G k.val ≤ agree F k.val := by
      apply (test _ _ _).mpr
      intro i x
      apply ((test G k.val _).mp inf_le_right i x).trans
      rw [inf_right_comm,inf_right_comm c _ (F i x),eq]
    have hprev : c ⊓ agree G k.val ≤ ⨆ u : Iio j, agree F u.val :=
      le_iSup_of_le k hk
    exact (le_inf (inf_le_left.trans (hc.trans inf_le_right)) hprev).trans_eq compl_inf_eq_bot
  let canonical (j : V) := leastRead (agree (T j)) j
  refine ⟨⟨T,rows,canonical,?_,?_⟩⟩
  · intro F hF
    let pick := leastRead (agree F)
    have he (j : V) := (test F j (pick j)).mp inf_le_left
    exact ⟨pick,(leastRead_cover _).trans (full F hF),
      fun _ _ hn => leastRead_disjoint _ hn,
      fun j => transfer F (T j) j (pick j) (fun i x => (he j i x).symm) le_rfl,he⟩
  · intro j k c hj hk h ne
    have h' := transfer (T j) (T k) j c h hj
    exact bot_unique ((le_inf h' hk).trans (disjoint_iff_inf_le.mp (leastRead_disjoint _ ne)))

open scoped Classical in
/-- Read the canonical label of a vector restricted to S and filled
outside S by the fixed value z. -/
theorem VectorBank.truncate (v : VectorBank P I b) (S : Set I) (z j : V) :
    ∃ pick : V → B, (⨆ k, pick k) = ⊤ ∧
      (∀ k l, k ≠ l → Disjoint (pick k) (pick l)) ∧ (∀ k, pick k ≤ v.canonical k) ∧
      ∀ k i x, pick k ⊓ v.table k i x =
        pick k ⊓ (if i ∈ S then v.table j i else fun y => if y = z then ⊤ else ⊥) x := by
  apply v.cover (fun i => if i ∈ S then v.table j i else fun y => if y = z then ⊤ else ⊥)
  constructor
  · intro i
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      exact (v.rows j).1 i
    · exact top_unique (le_iSup_of_le z (by simp [hi]))
  · intro i x y ne
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      exact (v.rows j).2 i x y ne
    · rcases eq_or_ne x z with rfl|hn
      · simp [hi,Ne.symm ne]
      · simp [hi,hn]

#print axioms vector_bank
#print axioms VectorBank.truncate
end MixedBV
end
