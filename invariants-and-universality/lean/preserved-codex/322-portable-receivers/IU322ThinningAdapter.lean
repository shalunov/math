import IU322Portable

/-! Literal unary supports and arbitrary further embeddings. -/
open Function Set IU321
open scoped Classical IU321
noncomputable section
namespace IU322

theorem pair_comp {α β γ : Type} (e : α ↪ β) (f : β ↪ γ) (a : Pairs α) :
    mapPair f (mapPair e a) = mapPair (e.trans f) a := by
  obtain ⟨p,rfl⟩ := pair_surj a
  rw [mapPair_pair,mapPair_pair,mapPair_pair]
  rfl

/-- A valid lift for an arbitrary further injection on infinite sets.
No requirement on its output for presentations of finite sets. -/
theorem extend_lift (t : X ↪ X) (L : ENum → ENum) (hL : Measurable L)
    (ok : ∀ a (x : X), (denote a).1 = x.1 → (denote (L a)).1 = (t x).1)
    {e : Xh ↪ X} (he : BorelLift e) : BorelLift (e.trans t) := by
  obtain ⟨P,mP,hP⟩ := he
  exact ⟨L ∘ P,hL.comp mP,fun a => ok (P a) _ (hP a)⟩

/-- Feed the unary theorem an actual map on X with a total lift on blanks.
For an embedding on X use padding.trans t as u. -/
theorem unary_input (u : Xh ↪ X) (hu : BorelLift u) :
    ∃ L : ENum → ENum, Measurable L ∧
      ∀ (a : ENum) (x : X), (denote a).1 = x.1 →
        denote (L a) = forgetX ((inclusion.trans u) x) := by
  obtain ⟨L,mL,hL⟩ := hu
  refine ⟨L,mL,fun a x h => Subtype.ext ?_⟩
  rw [hL,show denote a = inclusion x from Subtype.ext h]
  rfl

/-- Intersection over all occurrences for the single unary list. -/
def supportOf (v : Xh ↪ X) (w : CE.C) : Set CE.C :=
  {r | ∀ x : Xh, w ∈ (v x).1 → r ∈ x.1}

def labels (v : Xh ↪ X) (d : Finset CE.C) : Set CE.C :=
  {w | (∃ x : Xh, w ∈ (v x).1) ∧ supportOf v w = ↑d}

theorem varies (v : Xh ↪ X) : ∃ a b, (v a).1 ≠ (v b).1 := by
  let r : CE.C := fun _ => false
  refine ⟨⟨∅,countable_empty⟩,⟨{r},countable_singleton r⟩,fun eq => ?_⟩
  have h : (∅ : Set CE.C) = {r} := congrArg Subtype.val (v.injective (Subtype.ext eq))
  exact Set.singleton_ne_empty r h.symm

theorem labels_disjoint (v : Xh ↪ X) (d d' : Finset CE.C) (w : CE.C)
    (h : w ∈ labels v d) (k : w ∈ labels v d') : d = d' :=
  Finset.coe_injective (h.2.symm.trans k.2)

/-- The first two hypotheses are the finite-support and occurrence
clauses for a single unary list. They imply the free union pointwise. -/
theorem unary_union (v : Xh ↪ X)
    (fin : ∀ w, (∃ x : Xh, w ∈ (v x).1) → (supportOf v w).Finite)
    (locality : ∀ (w : CE.C) (x y : Xh), w ∈ (v x).1 →
      (∀ r ∈ supportOf v w, r ∈ x.1 ↔ r ∈ y.1) → w ∈ (v y).1)
    (x : Xh) (w : CE.C) :
    w ∈ (v x).1 ↔ ∃ d : Finset CE.C, (↑d : Set CE.C) ⊆ x.1 ∧ w ∈ labels v d := by
  constructor
  · intro h
    have occ : ∃ y, w ∈ (v y).1 := ⟨x,h⟩
    have f := fin w occ
    refine ⟨f.toFinset,?_,occ,f.coe_toFinset.symm⟩
    rw [f.coe_toFinset]
    exact fun _ hr => hr x h
  · rintro ⟨d,sub,⟨y,hy⟩,eq⟩
    exact locality w y x hy fun r hr => iff_of_true (hr y hy) (sub (eq ▸ hr))

/-- One e works for every support, including the empty support, and every
pair of rules. The proposed t need not preserve shapes. -/
theorem from_unary_supports (t : X ↪ X) (e : Xh ↪ X) (he : PreservesShapes e)
    (fin : ∀ w, (∃ x : Xh, w ∈ (t (e x)).1) → (supportOf (e.trans t) w).Finite)
    (locality : ∀ (w : CE.C) (x y : Xh), w ∈ (t (e x)).1 →
      (∀ r ∈ supportOf (e.trans t) w, r ∈ x.1 ↔ r ∈ y.1) → w ∈ (t (e y)).1)
    (rich : (∃ a b, (t (e a)).1 ≠ (t (e b)).1) →
      ∀ d, (labels (e.trans t) d).Infinite) :
    PreservesShapes (e.trans t) ∧
    (∀ d, (labels (e.trans t) d).Countable ∧ (labels (e.trans t) d).Infinite) ∧
    (∀ (m : ℕ) (s : Fin m → Xh),
      range (column (forgetX ∘ (e.trans t) ∘ s)) ∪ {∅} = shape s) ∧
    ∀ r s : Rule,
      ((∀ a c : Pairs X, output r (mapPair t a) = output r (mapPair t c) ↔
        output s (mapPair t a) = output s (mapPair t c)) → r = s) ∧
      ((∀ a c : Pairs X, output r (mapPair t a) = output r (mapPair t c) ↔
        output s a = output s c) → r = s) := by
  let v := e.trans t
  have inf := rich (varies v)
  have ne := fun d => (inf d).nonempty
  have dis := labels_disjoint v
  have free := unary_union v fin locality
  refine ⟨(thinning t e he _ ne dis free).1,?_,?_,no_collapse_of_blocks t e he _ ne dis free⟩
  · intro d
    let a : Xh := ⟨↑d,d.countable_toSet⟩
    exact ⟨(v a).2.1.mono fun w h => (free a w).mpr ⟨d,Subset.rfl,h⟩,inf d⟩
  · intro m s
    let z := forgetX ∘ v ∘ s
    have col (d : Finset CE.C) (w : CE.C) (hw : w ∈ labels v d) :
        column z w = block s d := by
      ext i
      change w ∈ (v (s i)).1 ↔ (↑d : Set CE.C) ⊆ (s i).1
      rw [free]
      exact ⟨by rintro ⟨c,k,hc⟩; rwa [dis d c w hw hc],fun k => ⟨d,k,hw⟩⟩
    apply Subset.antisymm
    · rintro _ (⟨w,rfl⟩|h)
      · by_cases h : ∃ i, w ∈ (v (s i)).1
        · obtain ⟨i,hi⟩ := h
          obtain ⟨d,_,hw⟩ := (free _ _).mp hi
          exact .inr ⟨d,(col d w hw).symm⟩
        · exact .inl (eq_empty_of_forall_notMem fun i hi => h ⟨i,hi⟩)
      · exact .inl h
    · rintro _ (h|⟨d,rfl⟩)
      · exact .inr h
      · obtain ⟨w,hw⟩ := ne d
        exact .inl ⟨w,col d w hw⟩

/-- Pull back a proposed identification along inclusion. This covers the
larger domain, with finite and empty parameters, on the very same copy. -/
theorem arbitrary_domain (u : Xh ↪ X) (hu : BorelLift u)
    (e : Xh ↪ X) (hl : BorelLift e) (he : PreservesShapes e)
    (fin : ∀ w, (∃ x : Xh, w ∈ (u (inclusion (e x))).1) →
      (supportOf (e.trans (inclusion.trans u)) w).Finite)
    (locality : ∀ (w : CE.C) (x y : Xh), w ∈ (u (inclusion (e x))).1 →
      (∀ r ∈ supportOf (e.trans (inclusion.trans u)) w, r ∈ x.1 ↔ r ∈ y.1) →
        w ∈ (u (inclusion (e y))).1)
    (rich : (∃ a b, (u (inclusion (e a))).1 ≠ (u (inclusion (e b))).1) →
      ∀ d, (labels (e.trans (inclusion.trans u)) d).Infinite) :
    BorelLift (e.trans (inclusion.trans u)) ∧
    PreservesShapes (e.trans (inclusion.trans u)) ∧
    ∀ r s : Rule,
      ((∀ a c : Pairs Xh, output r (mapPair u a) = output r (mapPair u c) ↔
        output s (mapPair u a) = output s (mapPair u c)) → r = s) ∧
      ((∀ a c : Pairs Xh, output r (mapPair u a) = output r (mapPair u c) ↔
        unorderedKey s a = unorderedKey s c) → r = s) := by
  obtain ⟨L,mL,ok⟩ := unary_input u hu
  obtain ⟨shape,_,_,h⟩ := from_unary_supports (inclusion.trans u) e he fin locality rich
  refine ⟨extend_lift _ L mL (fun a x h => congrArg Subtype.val (ok a x h)) hl,
    shape,fun r s => ⟨fun H => (h r s).1 ?_,fun H => (h r s).2 ?_⟩⟩
  · intro a c
    simpa only [pair_comp] using H (mapPair inclusion a) (mapPair inclusion c)
  · intro a c
    simpa only [pair_comp,output] using H (mapPair inclusion a) (mapPair inclusion c)

/-- Padding before an unrestricted further embedding on the infinite
domain. This also converts a comparison against an unthinned rule. -/
theorem padded_comparison (t : X ↪ X) (r s : Rule) :
    ((∀ a c : Pairs X, output r (mapPair t a) = output r (mapPair t c) ↔
      output s (mapPair t a) = output s (mapPair t c)) →
     ∀ a c : Pairs Xh, output r (mapPair (padding.trans t) a) =
       output r (mapPair (padding.trans t) c) ↔ output s (mapPair (padding.trans t) a) =
       output s (mapPair (padding.trans t) c)) ∧
    ((∀ a c : Pairs X, output r (mapPair t a) = output r (mapPair t c) ↔
      output s a = output s c) →
     ∀ a c : Pairs Xh, output r (mapPair (padding.trans t) a) =
       output r (mapPair (padding.trans t) c) ↔ unorderedKey s a = unorderedKey s c) := by
  constructor <;> intro H a c <;> rw [← pair_comp,← pair_comp,H]
  · exact output_on_copy s padding_shapes a c

theorem padded_input (t : X ↪ X) (L : ENum → ENum) (hL : Measurable L)
    (ok : ∀ a (x : X), (denote a).1 = x.1 → (denote (L a)).1 = (t x).1) :
    BorelLift (padding.trans t) ∧
    ∃ K : ENum → ENum, Measurable K ∧
      ∀ (a : ENum) (x : X), (denote a).1 = x.1 →
        denote (K a) = forgetX (t (padding (inclusion x))) := by
  have hu := extend_lift t L hL ok padding_lift
  exact ⟨hu,unary_input _ hu⟩

/-- The set in the square key is the actual set intersection. -/
theorem intersection_readout (r : Rule) (j : sIndex r = 1) (p : D)
    (hp : Inc (p.trans inclusion)) :
    MixedBorel arity (fun _ q => output r (pair q)) ∧
    output r (pair p) = (separate r,Datum.one ((p 0).1 ∩ (p 1).1)) ∧
    (Disjoint (p 0).1 (p 1).1 → output r (pair p) = (separate r,Datum.one ∅)) := by
  have h : output r (pair p) = (separate r,Datum.one ((p 0).1 ∩ (p 1).1)) := by
    rw [output_pair]
    change key r (p.trans inclusion) = _
    rw [box_key _ _ hp,j]
    rfl
  exact ⟨output_borel r,h,fun dis => by rw [h,Set.disjoint_iff_inter_eq_empty.mp dis]⟩

end IU322
