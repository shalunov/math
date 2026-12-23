module
public import JointGroupsTableTensorBoundsExact
public import JointGroupsWeakLowerExact
public import JointGroupsWordSupportExact
public import JointGroupsSmallDivisibleExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev WordGlyph := Option (ULift.{u} RationalDivisibleAtom)

instance wordGlyphCountable : Countable (WordGlyph.{u}) := by
  have : Countable RationalDivisibleAtom := rationalDivisibleAtom_countable
  infer_instance

def weakPalette {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    (a.ord.ToType ⊕ WordGlyph.{u}) ↪ a.ord.ToType := by
  apply toOrdinalSlots
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (add_le_add le_rfl (Cardinal.mk_le_aleph0.trans ha)).trans_eq (Cardinal.add_eq_self ha)

def zeroOrdinalSlot {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) : a.ord.ToType :=
  Classical.choice (Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le ha).ne'))

def wordRequestLabel {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (x : SmallDivisible a) (k : ℕ) : a.ord.ToType :=
  weakPalette ha
    (if k%2 = 0 then .inl (wordIndex (supportWord x) (zeroOrdinalSlot ha) (k/2))
      else .inr (wordGlyph (supportWord x) (k/2)))

def weakStageTable {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    {I : ℕ → Type u} (hI : ∀ n, Cardinal.mk (I n) ≤ a) (v : ∀ n, I n → I n → SmallDivisible a) :
    TableCode a.ord.ToType a :=
  tableFrom (toOrdinalSlots (packedLeft_card ha hI)) (toOrdinalSlots (packedRight_card ha hI))
    (fun r c => if h : r.1 = c.1 then wordRequestLabel ha (v r.1 r.2.1 (h.symm ▸ c.2)) r.2.2
      else weakPalette ha (Sum.inr none))

abbrev weakShadow {b : Cardinal.{u}} (H : TableCode b.ord.ToType b) : TableCode (ULift.{u} Bool) b :=
  ⟨H.rows,H.cols,fun _ _ => ⟨false⟩⟩

def readWeakPalette {b : Cardinal.{u}} (H : TableCode b.ord.ToType b) (tag : WordGlyph.{u} → b.ord.ToType)
    (l : TableLeft (weakShadow H)) (r : TableRight (weakShadow H)) : SmallDivisible b :=
  readWord tag (fun k => H.val (l.1 (2*k)) r.1) (fun k => H.val (l.1 (2*k+1)) r.1)

theorem weakFrom_receiving_labels {A B : Type u} {a b : Cardinal.{u}}
    {fr : A ↪ a.ord.ToType} {fc : B ↪ a.ord.ToType} {F : A → B → a.ord.ToType}
    {H : TableCode b.ord.ToType b} (h : WeakTableReceives (tableFrom fr fc F) H) :
    ∃ (r : A ↪ H.rows) (c : B ↪ H.cols) (p : a.ord.ToType ↪ b.ord.ToType),
      ∀ x y, H.val (r x) (c y) = p (F x y) := by
  obtain ⟨r,c,p,h⟩ := h
  let e := Equiv.ofInjective fr fr.injective
  let f := Equiv.ofInjective fc fc.injective
  refine ⟨e.toEmbedding.trans r,f.toEmbedding.trans c,p,?_⟩
  intro x y
  have hh := h (e x) (f y)
  change H.val (r (e x)) (c (f y)) = p (F (e.symm (e x)) (f.symm (f y))) at hh
  change H.val (r (e x)) (c (f y)) = p (F x y)
  simpa only [Equiv.symm_apply_apply] using hh

theorem weakStageTable_matching {I : ℕ → Type u} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hI : ∀ n, Cardinal.mk (I n) ≤ a) (ord : ∀ n, I n → ℕ) (v : ∀ n, I n → I n → SmallDivisible a)
    (H : TableCode b.ord.ToType b) (h : WeakTableReceives (weakStageTable ha hI v) H) :
    ∃ (tag : WordGlyph.{u} → b.ord.ToType) (E : a.ord.ToType ↪ b.ord.ToType)
      (left : ∀ n, I n ↪ TableLeft (weakShadow H)) (right : ∀ n, I n ↪ TableRight (weakShadow H)),
      (∀ n x, (left n x).2 = ord n x) ∧ (∀ n y, (right n y).2 = ord n y) ∧
      ∀ n x y, readWeakPalette H tag (left n x) (right n y) = Finsupp.embDomain E (v n x y) := by
  obtain ⟨r,c,p,hc⟩ := weakFrom_receiving_labels h
  let left (n : ℕ) : I n ↪ TableLeft (weakShadow H) :=
    ⟨fun x => ((fun k => r ⟨n,x,k⟩),ord n x),fun x y hxy => by
      have hh := congrArg (fun z : TableLeft (weakShadow H) => z.1 0) hxy
      have he := r.injective hh
      cases he
      rfl⟩
  let right (n : ℕ) : I n ↪ TableRight (weakShadow H) :=
    ⟨fun y => (c ⟨n,y⟩,ord n y),fun x y hxy => by
      have hh := congrArg (fun z : TableRight (weakShadow H) => z.1) hxy
      have he := c.injective hh
      cases he
      rfl⟩
  let E : a.ord.ToType ↪ b.ord.ToType :=
    (⟨Sum.inl,Sum.inl_injective⟩ : a.ord.ToType ↪ _).trans ((weakPalette ha).trans p)
  let tag (c : WordGlyph.{u}) := p (weakPalette ha (Sum.inr c))
  have ht : Function.Injective tag := p.injective.comp ((weakPalette ha).injective.comp Sum.inr_injective)
  refine ⟨tag,E,left,right,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro n x y
  let S := supportWord (v n x y)
  have hc₀ (k : ℕ) : H.val (r ⟨n,x,k⟩) (c ⟨n,y⟩) =
      p (wordRequestLabel ha (v n x y) k) := by
    simpa using hc ⟨n,x,k⟩ ⟨n,y⟩
  have hi : (fun k => H.val (r ⟨n,x,2*k⟩) (c ⟨n,y⟩)) = (fun k => E (wordIndex S (zeroOrdinalSlot ha) k)) := by
    funext k
    rw [hc₀]
    have h₁ : (2*k)%2 = 0 := by omega
    have h₂ : (2*k)/2 = k := by omega
    simp only [wordRequestLabel,h₁,h₂,ite_true]
    rfl
  have hd : (fun k => H.val (r ⟨n,x,2*k+1⟩) (c ⟨n,y⟩)) = (fun k => tag (wordGlyph S k)) := by
    funext k
    rw [hc₀]
    have h₁ : ¬ (2*k+1)%2 = 0 := by omega
    have h₂ : (2*k+1)/2 = k := by omega
    simp only [wordRequestLabel,ite_eq_right h₁,h₂]
    rfl
  change readWord tag (fun k => H.val (r ⟨n,x,2*k⟩) (c ⟨n,y⟩))
    (fun k => H.val (r ⟨n,x,2*k+1⟩) (c ⟨n,y⟩)) = _
  rw [hi,hd,readWord_recovers tag ht E,wordSum_map_embDomain]
  exact congrArg (Finsupp.embDomain E) (wordSum_supportWord _)

#print axioms weakStageTable_matching
end
end IU.Root.Ch17.JointGroups
