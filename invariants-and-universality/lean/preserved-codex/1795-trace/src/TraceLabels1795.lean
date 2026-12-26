import TraceProbe1795

/-! Encode the entire graph of a face labeling as one subset of the
label ordinal. Use the donor's W-name read operation at each key. -/
noncomputable section
namespace IU1795
open Filter Cardinal IU1631 IU1794 IU1794.Extension IU1632 EastonBV EastonBV.Name
universe u
variable {B A I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

def unpack (e : A × Color κ ↪ Color κ) (a : Name B) : Name B :=
  .sup (A × Color κ) (fun p => pair (check (Raw.label p.1)) (checked B p.2))
    (fun p => mem (checked B (e p)) a)

theorem unpack_key (e : A × Color κ ↪ Color κ) (a : Name B) (i : A) (y : Name B) :
    Raw.atKey (unpack e a) i y =
      ⨆ j : Color κ, mem (checked B (e (i,j))) a ⊓ beq y (checked B j) := by
  classical
  change (⨆ p : A × Color κ, mem (checked B (e p)) a ⊓
    beq (pair (check (Raw.label i)) y) (pair (check (Raw.label p.1)) (checked B p.2))) = _
  simp only [canonicalPair_beq_eq]
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨k,j⟩
    by_cases h : i = k
    · subst k
      exact le_iSup_of_le j (inf_le_inf_left _ inf_le_right)
    · change mem _ a ⊓ (beq (check (Raw.label i)) (check (Raw.label k)) ⊓ _) ≤ _
      rw [check_beq, ite_eq_right (fun a => h (Raw.label_inj i k a)),bot_inf_eq,inf_bot_eq]
      exact bot_le
  · refine iSup_le fun j => le_iSup_of_le (i,j) ?_
    simp only [beq_refl,top_inf_eq,le_refl]

theorem unpack_truth (e : A × Color κ ↪ Color κ) (a : Name B) (i : A) (y : Name B) :
    Truth (Raw.atKey (unpack e a) i y) (fun M G =>
      ∃ j : Color κ, Has M j ∧ In G (checked B (e (i,j))) a ∧ Same G y (checked B j)) := by
  rw [unpack_key]
  exact Truth.someS fun j => (Truth.atom _).and (Truth.atom _)

/-- Pull an arbitrary function on a traced key set back from the
κ power object. Uniqueness is needed only on owned names. -/
theorem graphOfPower (e : A × Color κ ↪ Color κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Roster G κ → CompletePower G κ →
      ∀ f : Trace M A → Trace M (Color κ), ∃ F : Name B, Own M F ∧ Reads G A F ∧
        ∀ i : Trace M A, Same G (Raw.read F i.val) (checked B (f i).val) := by
  have h : ∀ᶠ M in club, ∀ a : Name B, Own M a → ∀ i : A, Has M i →
      ∀ y : Name B, Own M y → ∀ G : Generic M B, G.holds (Raw.atKey (unpack e a) i y) ↔
        ∃ j : Color κ, Has M j ∧ In G (checked B (e (i,j))) a ∧ Same G y (checked B j) :=
    diagonal fun a => diagonalS fun i => diagonal fun y => unpack_truth e a i y
  filter_upwards [h,diagonal (fun a : Name B => own (unpack e a)),
    diagonalS (fun i : A => diagonalS (fun j : Color κ => has (e (i,j)))),
    read_values (B := B) A] with M ht ho he hr G rost cp f
  let g (i : Trace M A) (j : Trace M (Color κ)) : Trace M (Color κ) :=
    ⟨e (i.val,j.val),he _ i.property _ j.property⟩
  obtain ⟨⟨_,a,ha,_,rfl⟩,eq⟩ := cp (Set.range fun i => g i (f i))
  have mem_iff (i : Trace M A) (j : Trace M (Color κ)) :
      In G (checked B (e (i.val,j.val))) a ↔ j = f i := by
    change g i j ∈ support G κ a ↔ _
    change support G κ a = _ at eq
    rw [eq]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨l,r⟩ := Prod.mk.inj (e.injective (congrArg Subtype.val hk))
      exact (Subtype.ext r).symm.trans (congrArg f (Subtype.ext l))
    · rintro rfl
      exact ⟨i,rfl⟩
  have valueAt (i : Trace M A) (y : Name B) (hy : Own M y) :
      In G (pair (check (Raw.label i.val)) y) (unpack e a) ↔ Same G y (checked B (f i).val) := by
    apply (ht a ha _ i.property y hy G).trans
    constructor
    · rintro ⟨j,hj,hmem,hval⟩
      have hj' := (mem_iff i ⟨j,hj⟩).mp hmem
      exact (congrArg (fun z : Trace M (Color κ) => Same G y (checked B z.val)) hj') ▸ hval
    · exact fun hy' => ⟨_,(f i).property,(mem_iff i (f i)).mpr rfl,hy'⟩
  have reads : Reads G A (unpack e a) := by
    constructor
    · intro i hi
      have ownY := rost.1 _ (f ⟨i,hi⟩).property
      exact ⟨_,ownY,(valueAt ⟨i,hi⟩ _ ownY).mpr (reflexive _ _)⟩
    · intro i hi x hx y hy hxy
      exact Same.trans ((valueAt ⟨i,hi⟩ _ hx).mp hxy.1)
        (Same.symm ((valueAt ⟨i,hi⟩ _ hy).mp hxy.2))
  refine ⟨_,ho a ha,reads,fun i => ?_⟩
  obtain ⟨hy,hv⟩ := hr _ (ho a ha) _ i.property
  exact (valueAt i _ hy).mp (hv G reads)

variable (X : I → Type u)

theorem forget_inj : Function.Injective (forgetFace X (M := M)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain ⟨rfl,h⟩ := Sigma.mk.inj e
  exact congrArg (Sigma.mk _) (funext fun k => Subtype.ext (congrFun (eq_of_heq h) k))

theorem faceGraphCode [Finite I] (hk : ℵ₀ ≤ κ) (hx : ∀ i, #(X i) ≤ κ) :
    Nonempty (TaggedFace X × Color κ ↪ Color κ) := by
  have hl : #(TaggedFace X) ≤ κ := by
    have hf (i : I) : #(Face X i) ≤ κ :=
      tuple_bound (X := fun j : {j : I // j ≠ i} => X j.val) hk (fun j => hx j.val)
    rw [TaggedFace,mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => κ) hf).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' ((lt_aleph0_iff_finite.mpr inferInstance).le.trans hk)
      le_rfl).trans_eq (mul_eq_self hk)
  apply (Cardinal.le_def _ _).mp
  rw [mk_prod,lift_id,lift_id,mk_ord_toType]
  exact (mul_le_mul' hl le_rfl).trans_eq (mul_eq_self hk)

theorem labelsFromPower [Fintype I] [Nontrivial I] (hk : ℵ₀ ≤ κ) (hx : ∀ i, #(X i) ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, InterpretedFaces G κ θ X →
      CompletePower G κ → LabelGraphs X G κ := by
  classical
  obtain ⟨e⟩ := faceGraphCode X hk hx
  filter_upwards [graphOfPower (B := B) e,has (zeroColor hk)] with M hg hz G h cp f
  let d : Trace M (Color κ) := ⟨_,hz⟩
  let inj : TaggedFace (Axes X M) → Trace M (TaggedFace X) :=
    fun a => ⟨_,h.domains.face a⟩
  have hi : Function.Injective inj :=
    fun _ _ eq => forget_inj X (congrArg Subtype.val eq)
  let z := labelEquiv M κ ∘ f
  let g := Function.extend inj z (fun _ => d)
  obtain ⟨F,hF,reads,he⟩ := hg G h.semantics.labels cp g
  refine ⟨F,hF,⟨reads,fun a ha => ?_⟩,fun a => ?_⟩
  · exact (h.semantics.labels.2 _ (h.domains.readFace _ hF _ ha)).mpr ⟨_,he ⟨a,ha⟩⟩
  · have eq := he (inj a)
    rw [show g (inj a) = z a from hi.extend_apply _ _ _] at eq
    exact eq

end IU1795
