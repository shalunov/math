module
public import TwoPositionScaleEquivalence
public import ExactPadding
public import TwoPositionColoredCandidates

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.Sorted
noncomputable section
open Classical RecordBank
open FiniteIncidence

variable {I : Type u} [LinearOrder I] (S : RecordBank.Scales I)

abbrev SortKey (I : Type u) := I ⊕ I
def cap : SortKey (I := I) → Cardinal.{u}
  | .inl i => S.t i
  | .inr i => σ S i

abbrev Color := {c : SortKey (I := I) // 0 < cap S c}

def fitsEdge : SortKey (I := I) → Cardinal.{u} → SortKey (I := I) → Cardinal.{u} → Prop
  | .inl i, d, .inl j, e =>
      i = j ∨ (S.succ i = j ∧ σ S j < d) ∨ (S.succ j = i ∧ σ S i < e)
  | .inl i, _, .inr j, e => i = j ∧ σ S i < e
  | .inr i, d, .inl j, _ => i = j ∧ σ S j < d
  | .inr _, _, .inr _, _ => False

theorem fitsEdge_symm {x y : SortKey (I := I)} {d e : Cardinal.{u}} :
    fitsEdge S x d y e → fitsEdge S y e x d := by
  rcases x with (i|i) <;> rcases y with (j|j)
  · rintro (h|h|h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · exact fun ⟨h,hh⟩ => ⟨h.symm,hh⟩
  · exact fun ⟨h,hh⟩ => ⟨h.symm,hh⟩
  · exact False.elim

structure Layered (κ : Cardinal.{u}) where
  base : IU.Root.GraphCode κ
  code : base.verts → κ.ord.ToType
  color : base.verts → Color S
  size_color : ∀ c, Cardinal.mk {x : base.verts // color x = c} ≤ cap S c.val
  actual_degree : ∀ x, IU.Root.valency base.graph x ≤ (Ordinal.ToType.toOrd (code x)).val.card
  edges : ∀ ⦃x y⦄, base.graph.Adj x y →
    fitsEdge S (color x).val (Ordinal.ToType.toOrd (code x)).val.card
      (color y).val (Ordinal.ToType.toOrd (code y)).val.card

namespace Layered
variable {κ : Cardinal.{u}}

def label (A : Layered S κ) (x : A.base.verts) : Cardinal.{u} :=
  (Ordinal.ToType.toOrd (A.code x)).val.card

theorem label_lt (A : Layered S κ) (x : A.base.verts) : A.label S x < κ :=
  Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (A.code x)).property

def LE (A B : Layered S κ) : Prop :=
  ∃ f : A.base.graph ↪g B.base.graph,
    (∀ x, B.label S (f x) = A.label S x) ∧ (∀ x, B.color (f x) = A.color x)

instance : Preorder (Layered S κ) where
  le := LE S
  le_refl _ := ⟨SimpleGraph.Embedding.refl,fun _ => rfl,fun _ => rfl⟩
  le_trans _ _ _ := fun ⟨f,hf,cf⟩ ⟨g,hg,cg⟩ =>
    ⟨g.comp f,fun x => (hg (f x)).trans (hf x),fun x => (cg (f x)).trans (cf x)⟩

def fromRaw {V : Type u} (G : SimpleGraph V) (hV : Cardinal.mk V ≤ κ)
    (d : V → Cardinal.{u}) (hd : ∀ x, d x < κ) (c : V → Color S)
    (hc : ∀ r, Cardinal.mk {x : V // c x = r} ≤ cap S r.val)
    (hD : ∀ x, IU.Root.valency G x ≤ d x)
    (hE : ∀ {x y}, G.Adj x y → fitsEdge S (c x).val (d x) (c y).val (d y)) : Layered S κ := by
  let H := IU.Root.GraphCode.ofGraph G hV
  let f := IU.Root.GraphCode.normalIso G hV
  let tag (p : V) : κ.ord.ToType := Ordinal.ToType.mk ⟨(d p).ord,Cardinal.ord_lt_ord.mpr (hd p)⟩
  have tag_lab (p : V) : (Ordinal.ToType.toOrd (tag p)).val.card = d p := by
    rw [show (Ordinal.ToType.toOrd (tag p)).val = (d p).ord from
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _),Cardinal.card_ord]
  refine ⟨H,tag ∘ f.symm,c ∘ f.symm,?_,?_,?_⟩
  · intro r
    let e : {x : H.verts // c (f.symm x) = r} ↪ {x : V // c x = r} :=
      ⟨fun x => ⟨f.symm x.val,x.property⟩,fun _ _ hh => Subtype.ext
        (f.symm.injective (congrArg (fun z : {x : V // c x = r} => z.val) hh))⟩
    exact (Cardinal.mk_le_of_injective e.injective).trans (hc r)
  · intro x
    exact ((IU.Root.valency_iso f.symm x).trans_le (hD (f.symm x))).trans_eq (tag_lab _).symm
  · intro x y h
    change fitsEdge S (c (f.symm x)).val ((Ordinal.ToType.toOrd (tag (f.symm x))).val.card)
      (c (f.symm y)).val ((Ordinal.ToType.toOrd (tag (f.symm y))).val.card)
    rw [tag_lab,tag_lab]
    exact hE (f.symm.toHom.map_adj h)

section FromRaw
variable {V : Type u} (G : SimpleGraph V) (hV : Cardinal.mk V ≤ κ)
    (d : V → Cardinal.{u}) (hd : ∀ x, d x < κ) (c : V → Color S)
    (hc : ∀ r, Cardinal.mk {x : V // c x = r} ≤ cap S r.val)
    (hD : ∀ x, IU.Root.valency G x ≤ d x)
    (hE : ∀ {x y}, G.Adj x y → fitsEdge S (c x).val (d x) (c y).val (d y))

def fromRawIso : G ≃g (fromRaw S G hV d hd c hc hD hE).base.graph :=
  IU.Root.GraphCode.normalIso G hV

theorem fromRaw_label (x : V) :
    (fromRaw S G hV d hd c hc hD hE).label S (fromRawIso S G hV d hd c hc hD hE x) = d x := by
  let f := IU.Root.GraphCode.normalIso G hV
  let y := f.symm (f x)
  let z : Set.Iio κ.ord := ⟨(d y).ord,Cardinal.ord_lt_ord.mpr (hd y)⟩
  change (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).val.card = d x
  have e := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply z)
  rw [e]
  change (d y).ord.card = d x
  rw [Cardinal.card_ord]
  exact congrArg d (f.symm_apply_apply x)

theorem fromRaw_color (x : V) :
    (fromRaw S G hV d hd c hc hD hE).color (fromRawIso S G hV d hd c hc hD hE x) = c x := by
  change c ((IU.Root.GraphCode.normalIso G hV).symm ((IU.Root.GraphCode.normalIso G hV) x)) = c x
  rw [RelIso.symm_apply_apply]

end FromRaw
end Layered

theorem color_small {χ : Cardinal.{u}} (hI : Cardinal.mk I ≤ χ) (hχ : ℵ₀ ≤ χ) :
    Cardinal.mk (Color S) ≤ χ := by
  apply (Cardinal.mk_subtype_le _).trans
  simp only [Cardinal.mk_sum,Cardinal.lift_id]
  exact Cardinal.add_le_of_le hχ hI hI

theorem cap_inf (c : Color S) : ℵ₀ ≤ cap S c.val := by
  rcases c with ⟨(i|i),h⟩
  · exact inf_t S i
  · exact inf_σ S (by
      by_contra! hnone
      have he : σ S i ≤ 0 := ciSup_le' fun (j : {j // j < i}) => (j.property.not_ge (hnone j.val)).elim
      exact h.not_ge he)

theorem cap_lt {κ : Cardinal.{u}} (hS : ∀ i, S.t i < κ) (c : Color S) :
    cap S c.val < κ := by
  rcases c with ⟨(i|i),_⟩
  · exact hS i
  · exact (σ_lt S i).trans (hS i)

#print axioms Layered.fromRaw
#print axioms Layered.fromRaw_label

end
end IU.Root.TwoPosition.Sorted

namespace IU.Root.TwoPosition.Sorted
noncomputable section
open Classical RecordBank
variable {I : Type u} [LinearOrder I] (S : RecordBank.Scales I)

def Main (i : I) : Color S := ⟨.inl i,Cardinal.aleph0_pos.trans_le (inf_t S i)⟩
def Port (i : I) (h : ∃ j, j < i) : Color S := ⟨.inr i,Cardinal.aleph0_pos.trans_le (inf_σ S h)⟩

variable (G : Guest S)

abbrev Far (i : I) :=
  {x : G.V // G.enter x < i ∧ ∀ j, S.predecessor i = some j → G.enter x < j}

abbrev Requests := G.V ⊕ (Σ i, Far S G i)

def original : Requests S G → G.V
  | .inl x => x
  | .inr ⟨_,x⟩ => x.val

def sort : Requests S G → Color S
  | .inl x => Main S (G.enter x)
  | .inr ⟨i,x⟩ => Port S i ⟨G.enter x.val,x.property.1⟩

def near (i j : I) : Prop := i = j ∨ S.succ i = j ∨ S.succ j = i

theorem near_symm {i j : I} (h : near S i j) : near S j i := by
  rcases h with (he|he|he)
  · exact Or.inl he.symm
  · exact Or.inr (Or.inr he)
  · exact Or.inr (Or.inl he)

theorem far_not_near {i : I} (x : Far S G i) : ¬ near S (G.enter x.val) i := by
  rintro (h|h|h)
  · exact x.property.1.ne h
  · exact (lt_irrefl _) (x.property.2 _ (S.pred_spec.mpr h))
  · exact x.property.1.not_ge (h ▸ (S.succ_gt i).le)

def queryAdj : Requests S G → Requests S G → Prop
  | .inl x,.inl y => G.G.Adj x y ∧ near S (G.enter x) (G.enter y)
  | .inl x,.inr ⟨i,y⟩ => G.G.Adj x y.val ∧ G.enter x = i
  | .inr ⟨i,x⟩,.inl y => G.G.Adj x.val y ∧ G.enter y = i
  | .inr _,.inr _ => False

def query : SimpleGraph (Requests S G) where
  Adj := queryAdj S G
  symm.symm := by
    rintro (x|⟨i,x⟩) (y|⟨j,y⟩) h
    · exact ⟨h.1.symm,near_symm S h.2⟩
    · exact ⟨h.1.symm,h.2⟩
    · exact ⟨h.1.symm,h.2⟩
    · exact h
  loopless.irrefl := by rintro (x|x) h; exact h.1.ne rfl; exact h

theorem query_adj_original {x y : Requests S G} (h : (query S G).Adj x y) :
    G.G.Adj (original S G x) (original S G y) := by
  rcases x with (x|⟨i,x⟩) <;> rcases y with (y|⟨j,y⟩)
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.elim

theorem query_near_fit {x y : G.V} (h : G.G.Adj x y) (hn : near S (G.enter x) (G.enter y)) :
    fitsEdge S (.inl (G.enter x)) (d S G x) (.inl (G.enter y)) (d S G y) := by
  rcases hn with (h0|h0|h0)
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨h0,G.gate h (h0 ▸ S.succ_gt _)⟩)
  · exact Or.inr (Or.inr ⟨h0,G.gate h.symm (h0 ▸ S.succ_gt _)⟩)

theorem query_fits {x y : Requests S G} (h : (query S G).Adj x y) :
    fitsEdge S (sort S G x).val (d S G (original S G x))
      (sort S G y).val (d S G (original S G y)) := by
  rcases x with (x|⟨i,x⟩) <;> rcases y with (y|⟨j,y⟩)
  · exact query_near_fit S G h.1 h.2
  · exact ⟨h.2,G.gate h.1.symm (h.2.symm ▸ y.property.1)⟩
  · exact ⟨h.2.symm,G.gate h.1 (h.2.symm ▸ x.property.1)⟩
  · exact h.elim

def queryNeighborhood (x : Requests S G) : (query S G).neighborSet x ↪ G.G.neighborSet (original S G x) where
  toFun y := ⟨original S G y.val,query_adj_original S G y.property⟩
  inj' := by
    intro y z h
    have he : original S G y.val = original S G z.val := congrArg Subtype.val h
    rcases y with ⟨(y|⟨i,y⟩),hy⟩ <;> rcases z with ⟨(z|⟨j,z⟩),hz⟩
    · exact Subtype.ext (congrArg Sum.inl he)
    · rcases x with (x|x)
      · change y = z.val at he
        have hn : near S (G.enter z.val) j := he ▸ (hz.2 ▸ near_symm S hy.2)
        exact (far_not_near S G z hn).elim
      · exact hz.elim
    · rcases x with (x|x)
      · change y.val = z at he
        have hn : near S (G.enter y.val) i := he.symm ▸ (hy.2 ▸ near_symm S hz.2)
        exact (far_not_near S G y hn).elim
      · exact hy.elim
    · rcases x with (x|x)
      · have hij : i = j := hy.2.symm.trans hz.2
        subst j
        exact Subtype.ext (congrArg (fun z : Far S G i => (Sum.inr ⟨i,z⟩ : Requests S G)) (Subtype.ext he))
      · exact hy.elim

theorem query_degree (x : Requests S G) : IU.Root.valency (query S G) x ≤ d S G (original S G x) :=
  Cardinal.mk_le_of_injective (queryNeighborhood S G x).injective

theorem requests_small {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ)
    (hV : Cardinal.mk G.V ≤ κ) : Cardinal.mk (Requests S G) ≤ κ := by
  have hP : Cardinal.mk (Σ i, Far S G i) ≤ κ := by
    rw [Cardinal.mk_sigma]
    apply (Cardinal.sum_le_sum _ _ (fun i => (Cardinal.mk_subtype_le _).trans hV)).trans
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self hκ)
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact Cardinal.add_le_of_le hκ hV hP

theorem queries_color (c : Color S) :
    Cardinal.mk {x : Requests S G // sort S G x = c} ≤ cap S c.val := by
  rcases c with ⟨(i|i),hc⟩
  · let f : {x : Requests S G // sort S G x = ⟨Sum.inl i,hc⟩} ↪ At S G i := by
      refine ⟨?_,?_⟩
      · rintro ⟨(x|⟨j,x⟩),h⟩
        · exact ⟨x,(Sum.inl.inj (congrArg Subtype.val h)).le⟩
        · exact False.elim (Sum.inr_ne_inl (congrArg Subtype.val h))
      · rintro ⟨(x|⟨j,x⟩),hx⟩ ⟨(y|⟨k,y⟩),hy⟩ he
        all_goals try exact False.elim (Sum.inr_ne_inl (congrArg Subtype.val hx))
        all_goals try exact False.elim (Sum.inr_ne_inl (congrArg Subtype.val hy))
        exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val he))
    exact (Cardinal.mk_le_of_injective f.injective).trans (G.size_layer i)
  · let f : {x : Requests S G // sort S G x = ⟨Sum.inr i,hc⟩} ↪
        {x : G.V // G.enter x < i} := by
      refine ⟨?_,?_⟩
      · rintro ⟨(x|⟨j,x⟩),h⟩
        · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val h))
        · exact ⟨x.val,(Sum.inr.inj (congrArg Subtype.val h)) ▸ x.property.1⟩
      · rintro ⟨(x|⟨j,x⟩),hx⟩ ⟨(y|⟨k,y⟩),hy⟩ he
        all_goals try exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val hx))
        all_goals try exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val hy))
        have hj : j = i := Sum.inr.inj (congrArg Subtype.val hx)
        have hk : k = i := Sum.inr.inj (congrArg Subtype.val hy)
        subst j
        subst k
        exact Subtype.ext (congrArg (fun z : Far S G i => (Sum.inr ⟨i,z⟩ : Requests S G))
          (Subtype.ext (congrArg (fun z : {x : G.V // G.enter x < i} => z.val) he)))
    exact (Cardinal.mk_le_of_injective f.injective).trans (G.size_past i)

#print axioms query_degree
#print axioms queries_color

end
end IU.Root.TwoPosition.Sorted

namespace IU.Root.TwoPosition.Sorted
noncomputable section
open Classical RecordBank ColorReadout ExactPadding

variable {I : Type u} [LinearOrder I] (S : RecordBank.Scales I)
variable {κ χ : Cardinal.{u}} (H : CappedGraph κ)

abbrev Markings :=
  LocatedMarkers H.val.graph (valency H.val.graph) χ (fun c : Color S => cap S c.val)

def markerView (p : Markings S (χ := χ) H) :=
  atPlacement H.val.graph (valency H.val.graph) (fun c : Color S => cap S c.val) (fun _ => le_rfl) p

def cleanGraph (p : Markings S (χ := χ) H) : SimpleGraph (Visible (markerView S H p)) where
  Adj x y := (colored (markerView S H p)).Adj x y ∧
    fitsEdge S (color (markerView S H p) x).val (restored (markerView S H p) x)
      (color (markerView S H p) y).val (restored (markerView S H p) y)
  symm.symm := fun _ _ h => ⟨h.1.symm,fitsEdge_symm S h.2⟩
  loopless.irrefl := fun _ h => h.1.ne rfl

theorem cleanDegree (p : Markings S (χ := χ) H) (x : Visible (markerView S H p)) :
    valency (cleanGraph S H p) x ≤ restored (markerView S H p) x :=
  (Cardinal.mk_le_mk_of_subset (fun _ h => h.1)).trans (restored_bounds_actual _ _)

def decode (p : Markings S (χ := χ) H) : Layered S κ :=
  Layered.fromRaw S (cleanGraph S H p) ((Cardinal.mk_subtype_le _).trans H.val.cardVertsLe)
    (restored (markerView S H p)) (fun x => (restored_le_before _ x).trans_lt (H.property x.val))
    (color (markerView S H p)) (actual_color_size _) (cleanDegree S H p) (fun h => h.2)

def decodeIso (p : Markings S (χ := χ) H) :
    cleanGraph S H p ≃g (decode S H p).base.graph :=
  Layered.fromRawIso S (cleanGraph S H p) ((Cardinal.mk_subtype_le _).trans H.val.cardVertsLe)
    (restored (markerView S H p)) (fun x => (restored_le_before _ x).trans_lt (H.property x.val))
    (color (markerView S H p)) (actual_color_size _) (cleanDegree S H p) (fun h => h.2)

theorem decoded_label (p : Markings S (χ := χ) H) (x : Visible (markerView S H p)) :
    (decode S H p).label S (decodeIso S H p x) = restored (markerView S H p) x :=
  Layered.fromRaw_label S (cleanGraph S H p) ((Cardinal.mk_subtype_le _).trans H.val.cardVertsLe)
    (restored (markerView S H p)) (fun x => (restored_le_before _ x).trans_lt (H.property x.val))
    (color (markerView S H p)) (actual_color_size _) (cleanDegree S H p) (fun h => h.2) x

theorem decoded_color (p : Markings S (χ := χ) H) (x : Visible (markerView S H p)) :
    (decode S H p).color (decodeIso S H p x) = color (markerView S H p) x :=
  Layered.fromRaw_color S (cleanGraph S H p) ((Cardinal.mk_subtype_le _).trans H.val.cardVertsLe)
    (restored (markerView S H p)) (fun x => (restored_le_before _ x).trans_lt (H.property x.val))
    (color (markerView S H p)) (actual_color_size _) (cleanDegree S H p) (fun h => h.2) x

theorem marking_bound (hχ : ℵ₀ ≤ χ) (hχκ : (2 : Cardinal.{u}) ^ χ ≤ κ)
    (hI : Cardinal.mk I ≤ χ) : Cardinal.mk (Markings S (χ := χ) H) ≤ κ :=
  placements_at_most_t _ _ χ κ _ hχ hχκ H.val.cardVertsLe (color_small S hI hχ) (fun _ => le_rfl)

section Code
variable (X : Layered S κ)

abbrev padding := χ.out

def markedCode : SimpleGraph (CodeVertex X.base.verts (Color S) (padding (χ := χ))) :=
  code X.base.graph X.color

def targetDegrees : CodeVertex X.base.verts (Color S) (padding (χ := χ)) → Cardinal.{u} :=
  codeLabel (X.label S) (fun c : Color S => cap S c.val) χ

theorem target_bound (hχ : ℵ₀ ≤ χ) (hI : Cardinal.mk I ≤ χ) (x : CodeVertex X.base.verts
    (Color S) (padding (χ := χ))) : valency (markedCode S (χ := χ) X) x ≤ targetDegrees S (χ := χ) X x :=
  code_label_bounds _ _ _ _ _ hχ (color_small S hI hχ) (Cardinal.mk_out _).le
    X.actual_degree (cap_inf S) X.size_color x

theorem target_lt (hκ : ℵ₀ ≤ κ) (hχκ : χ < κ) (ht : ∀ i, S.t i < κ) (x : CodeVertex X.base.verts
    (Color S) (padding (χ := χ))) : targetDegrees S (χ := χ) X x < κ :=
  code_labels_lt hκ _ _ _ (X.label_lt S) (cap_lt S ht) hχκ x

def codeCapped (hχ : ℵ₀ ≤ χ) (hχκ : χ < κ) (hI : Cardinal.mk I ≤ χ) (ht : ∀ i, S.t i < κ) :
    CappedGraph κ := by
  have hκ := hχ.trans hχκ.le
  let G := markedCode S (χ := χ) X
  let d := targetDegrees S (χ := χ) X
  have hc : Cardinal.mk (CodeVertex X.base.verts (Color S) (padding (χ := χ))) ≤ κ :=
    code_card hκ X.base.cardVertsLe ((color_small S hI hχ).trans hχκ.le)
      ((Cardinal.mk_out χ).le.trans hχκ.le)
  have hp := padded_size G d hκ hc (fun x => (target_lt S X hκ hχκ ht x).le)
  let K := GraphCode.ofGraph (padded G d) hp
  let iso := GraphCode.normalIso (padded G d) hp
  refine ⟨K,fun x => ?_⟩
  rw [valency_iso iso.symm]
  generalize hz : iso.symm x = z
  rcases z with (y|⟨y,p⟩)
  · have hh := padded_old_valency G d y (target_bound S X hχ hI y)
    exact hh.trans_lt (target_lt S X hκ hχκ ht y)
  · exact (padded_leaf_valency G d y p).trans_lt ((by simp : (1 : Cardinal.{u}) < ℵ₀).trans_le hκ)

def codeEmbedding (hχ : ℵ₀ ≤ χ) (hχκ : χ < κ) (hI : Cardinal.mk I ≤ χ) (ht : ∀ i, S.t i < κ) :
    markedCode S (χ := χ) X ↪g (codeCapped S X hχ hχκ hI ht).val.graph :=
  (GraphCode.normalIso _ _).toEmbedding.comp (ExactPadding.oldIn _ _)

theorem codeEmbedding_degree (hχ : ℵ₀ ≤ χ) (hχκ : χ < κ) (hI : Cardinal.mk I ≤ χ)
    (ht : ∀ i, S.t i < κ) (p : CodeVertex X.base.verts (Color S) (padding (χ := χ))) :
    valency (codeCapped S X hχ hχκ hI ht).val.graph (codeEmbedding S X hχ hχκ hI ht p) =
      targetDegrees S (χ := χ) X p :=
  (valency_iso (GraphCode.normalIso _ _) _).symm.trans
    (padded_old_valency _ _ p (target_bound S X hχ hI p))

end Code

theorem decode_receives {X : Layered S κ}
    (f : markedCode S (χ := χ) X ↪g H.val.graph)
    (hf : ∀ v, valency H.val.graph (f v) = targetDegrees S (χ := χ) X v) :
    ∃ p : Markings S (χ := χ) H, X ≤ decode S H p := by
  let g : Color S ↪ H.val.graph.neighborSet (f none) :=
    ⟨fun γ => ⟨f (vMarker γ),f.toHom.map_adj (show (markedCode S (χ := χ) X).Adj none (vMarker γ) by trivial)⟩,
      fun _ _ h => Sum.inl.inj (Sum.inr.inj (Option.some.inj (f.injective (congrArg Subtype.val h))))⟩
  let p : Markings S (χ := χ) H := ⟨⟨f none,hf none⟩,g,fun γ => (hf (vMarker γ)).le⟩
  let M := markerView S H p
  let e := f.comp (vOrigIn X.base.graph X.color)
  have hn (x : X.base.verts) : e x ∉ (Set.range M.mark ∪ M.extraExcluded) := by
    rintro (⟨γ,hh⟩|hh)
    · exact Sum.inr_ne_inl (Option.some.inj (f.injective hh))
    · have hx : e x = f none := hh
      exact Option.some_ne_none _ (f.injective hx)
  have ha (x : X.base.verts) (γ : Color S) : M.graph.Adj (e x) (M.mark γ) ↔ γ = X.color x :=
    f.map_adj_iff
  have hh (x : X.base.verts) : M.label (e x) = markedLabel (X.label S x) := hf (vOrig x)
  let j := coloredIn M e X.color hn ha
  have hl (x : X.base.verts) : restored M (j x) = X.label S x :=
    recovered_label M e X.color (X.label S) hn ha hh x
  have hc (x : X.base.verts) : color M (j x) = X.color x :=
    recovered_color M e X.color hn ha x
  let f' : X.base.graph ↪g cleanGraph S H p := ⟨j.toEmbedding,by
    intro x y
    constructor
    · exact fun q => j.map_adj_iff.mp q.1
    · intro q
      refine ⟨j.map_adj_iff.mpr q,?_⟩
      change fitsEdge S (color M (j x)).val (restored M (j x)) (color M (j y)).val (restored M (j y))
      rw [hc,hc,hl,hl]
      exact X.edges q⟩
  refine ⟨p,(decodeIso S H p).toEmbedding.comp f',fun x => ?_,fun x => ?_⟩
  · exact (decoded_label S H p (j x)).trans (hl x)
  · exact (decoded_color S H p (j x)).trans (hc x)

theorem sorted_lower {κ χ c : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) (hχκ : χ < κ)
    (htwo : (2 : Cardinal.{u}) ^ χ ≤ κ) (hI : Cardinal.mk I ≤ χ) (ht : ∀ i, S.t i < κ)
    (h : StrongReflection.GlobalCappedCover κ c) : Order.cof (Layered S κ) ≤ c * κ := by
  obtain ⟨F,hF,hcover⟩ := h
  let D (x : Σ H : F, Markings S (χ := χ) H.val) : Layered S κ := decode S x.1.val x.2
  have hsize : Cardinal.mk (Σ H : F, Markings S (χ := χ) H.val) ≤ c * κ := by
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : F => κ) :=
        Cardinal.sum_le_sum _ _ (fun H : F => marking_bound S H.val hχ htwo hI)
      _ = Cardinal.mk F * κ := Cardinal.sum_const' _ _
      _ ≤ c * κ := mul_le_mul' hF le_rfl
  apply (Order.cof_le (s := Set.range D) ?_).trans ((Cardinal.mk_range_le).trans hsize)
  intro X
  let J := codeCapped S (χ := χ) X hχ hχκ hI ht
  obtain ⟨H,hH,f,hf,_⟩ := hcover J
  let e := codeEmbedding S (χ := χ) X hχ hχκ hI ht
  have hh (v : CodeVertex X.base.verts (Color S) (padding (χ := χ))) :
      valency H.val.graph ((f.comp e) v) = targetDegrees S (χ := χ) X v :=
    (hf (e v)).symm.trans (codeEmbedding_degree S X hχ hχκ hI ht v)
  obtain ⟨p,hp⟩ := decode_receives S H (f.comp e) hh
  exact ⟨D ⟨⟨H,hH⟩,p⟩,⟨⟨⟨H,hH⟩,p⟩,rfl⟩,hp⟩

#print axioms sorted_lower

end
end IU.Root.TwoPosition.Sorted

namespace IU.Root.TwoPosition.Sorted
noncomputable section
open Classical RecordBank
variable {I : Type u} [LinearOrder I] (S : RecordBank.Scales I)
variable {κ : Cardinal.{u}} (U : Layered S κ)

def ASet (i : I) : Set U.base.verts := {x | U.color x = Main S i}
def BSet (i : I) : Set U.base.verts := {x | (U.color x).val = Sum.inr i}

theorem A_card (i : I) : Cardinal.mk (ASet S U i) ≤ S.t i :=
  U.size_color (Main S i)

theorem B_card (i : I) : Cardinal.mk (BSet S U i) ≤ σ S i := by
  by_cases h : ∃ j, j < i
  · have he : BSet S U i = {x | U.color x = Port S i h} :=
      Set.ext fun x => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    rw [he]
    exact U.size_color (Port S i h)
  · have hz : σ S i = 0 := le_antisymm (ciSup_le' (fun (j : {j : I // j < i}) =>
      (h ⟨j.val,j.property⟩).elim)) zero_le
    have hE : IsEmpty (BSet S U i) := ⟨fun x => by
      have hp : 0 < σ S i := show 0 < cap S (Sum.inr i) from x.property ▸ (U.color x.val).property
      exact hp.not_ge hz.le⟩
    rw [Cardinal.mk_eq_zero]
    exact zero_le

abbrev PrevKey (i : I) := Σ j : {j : I // S.predecessor i = some j}, Id S j.val
abbrev Pick (i : I) := Pinj (OlderId S i) (BSet S U i) × Option (PrevKey S i)

def prevIdEquiv {i j : I} (h : S.predecessor i = some j) : Id S j ≃ PrevKey S i where
  toFun x := ⟨⟨j,h⟩,x⟩
  invFun x := cast (congrArg (fun j : I => Id S j)
    (Option.some.inj (x.1.property.symm.trans h))) x.2
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,x⟩
    have he : k = j := Option.some.inj (hk.symm.trans h)
    subst k
    rfl

theorem sigma_of_pred {i j : I} (h : S.predecessor i = some j) : σ S i = S.t j :=
  (S.pred_spec.mp h) ▸ σ_succ S j

theorem picks_succ {i j : I} (h : S.predecessor i = some j) :
    Cardinal.mk (Pick S U i) ≤ S.t j := by
  have ha : Cardinal.mk (OlderId S i) ≤ S.ν j :=
    (Cardinal.mk_le_of_injective (olderPred S i j h).injective).trans ((pastId_le S j).trans (S.prior_base j))
  have hb : Cardinal.mk (BSet S U i) ≤ S.t j := (B_card S U i).trans_eq (sigma_of_pred S h)
  have hP : Cardinal.mk (PrevKey S i) = S.t j :=
    (Cardinal.mk_congr (prevIdEquiv S h)).symm.trans (Cardinal.mk_out _)
  have hO : Cardinal.mk (Option (PrevKey S i)) = S.t j := by
    rw [Cardinal.mk_option,hP,Cardinal.add_one_eq (inf_t S j)]
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,hO]
  exact (mul_le_mul' ((pinj_le (inf_t S j) ha hb).trans_eq (arithmetic_cap S j)) le_rfl).trans_eq
    (Cardinal.mul_eq_self (inf_t S j))

theorem picks_noPred {i : I} (h : S.predecessor i = none) :
    Cardinal.mk (Pick S U i) ≤ 2 ^ σ S i := by
  have hEmpty : IsEmpty (PrevKey S i) := ⟨fun ⟨x,_⟩ => by simpa [h] using x.property⟩
  have hO : Cardinal.mk (Option (PrevKey S i)) = 1 := by
    rw [Cardinal.mk_option,Cardinal.mk_eq_zero,zero_add]
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,hO,mul_one]
  by_cases hp : ∃ j, j < i
  · have hi := inf_σ S hp
    have hA := (Cardinal.mk_le_of_injective (olderInPast S i).injective).trans (pastId_le S i)
    have hPow := (Cardinal.power_le_power_right (c := σ S i) (Cardinal.cantor (σ S i)).le)
    have hEq : ((2 : Cardinal.{u}) ^ σ S i) ^ σ S i = 2 ^ σ S i := by
      rw [← Cardinal.power_mul,Cardinal.mul_eq_self hi]
    exact (pinj_le hi hA (B_card S U i)).trans (hPow.trans_eq hEq)
  · have himp : IsEmpty (OlderId S i) := ⟨fun ⟨j,_⟩ => hp ⟨j.val,j.property.1⟩⟩
    have hSub : Subsingleton (Pinj (OlderId S i) (BSet S U i)) :=
      ⟨fun f g => Subtype.ext (funext fun x => isEmptyElim x)⟩
    exact (subsingleton_card (A := Pinj (OlderId S i) (BSet S U i))).trans
      (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.power_ne_zero _ two_ne_zero))

theorem picks_le (i : I) : Cardinal.mk (Pick S U i) ≤ S.t i := by
  cases h : S.predecessor i with
  | none =>
    exact (picks_noPred S U h).trans ((Cardinal.power_le_power_left (by simp)
      (S.prior_base i)).trans_eq (S.t_eq i).symm)
  | some j => exact (picks_succ S U h).trans (S.strict (pred_lt S h)).le

theorem picks_gate (i : I) : Cardinal.mk (Pick S U i) ≤ Order.succ (σ S i) := by
  cases h : S.predecessor i with
  | none =>
    by_cases hh : ∃ j, j < i
    · exact (picks_noPred S U h).trans_eq (S.accum i hh h)
    · have he : σ S i = 0 := by
        apply le_antisymm ?_ zero_le
        exact ciSup_le' fun (x : {j : I // j < i}) => (hh ⟨x.val,x.property⟩).elim
      simpa [he] using picks_noPred S U h
  | some j => exact (picks_succ S U h).trans ((sigma_of_pred S h).symm.le.trans (Order.le_succ _))

abbrev Rec (i : I) := Pick S U i × ASet S U i
abbrev AllRec := Σ i, Rec S U i
abbrev AllPick := Σ i, Pick S U i

def pickId (i : I) : Pick S U i ↪ Id S i :=
  Classical.choice ((Cardinal.le_def _ _).mp ((picks_le S U i).trans_eq (Cardinal.mk_out _).symm))

def recId (i : I) : Rec S U i ↪ Id S i := by
  have h : Cardinal.mk (Rec S U i) ≤ S.t i := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' (picks_le S U i) (A_card S U i)).trans_eq (Cardinal.mul_eq_self (inf_t S i))
  exact Classical.choice ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_out _).symm))

def recPos (x : AllRec S U) : U.base.verts := x.2.2.val
def recPick (x : AllRec S U) : AllPick S U := ⟨x.1,x.2.1⟩

def recKey {i : I} (r : AllRec S U)
    (h : r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j) : OlderId S i :=
  ⟨⟨r.1,h⟩,recId S U r.1 r.2⟩

theorem recKey_inj {i : I} {x y : AllRec S U}
    {hx : x.1 < i ∧ ∀ j, S.predecessor i = some j → x.1 < j}
    {hy : y.1 < i ∧ ∀ j, S.predecessor i = some j → y.1 < j}
    (h : recKey S U x hx = recKey S U y hy) : x = y := by
  have hj := congrArg (fun k : OlderId S i => k.1.val) h
  rcases x with ⟨j,x⟩
  rcases y with ⟨k,y⟩
  change j = k at hj
  subst k
  apply congrArg (fun z : Rec S U j => (⟨j,z⟩ : AllRec S U))
  apply (recId S U j).injective
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

def prevKey {i : I} (r : AllRec S U) (h : S.predecessor i = some r.1) : PrevKey S i :=
  ⟨⟨r.1,h⟩,pickId S U r.1 r.2.1⟩

def oldRaw {i : I} (c : Pick S U i) (r : AllRec S U)
    (h : r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j) : Option U.base.verts :=
  match c.1.val (recKey S U r h) with
  | some p => if U.label S p.val = U.label S (recPos S U r) then some p.val else none
  | none => none

def sortedRead {i : I} (c : Pick S U i) (r : AllRec S U) : Option U.base.verts :=
  if h : S.predecessor i = some r.1 then
    if c.2 = some (prevKey S U r h) then some (recPos S U r) else none
  else if h' : r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j then
    oldRaw S U c r h'
  else none

def probes (i : I) : Set U.base.verts :=
  BSet S U i ∪ {x | ∃ j, S.predecessor i = some j ∧ x ∈ ASet S U j}

theorem probes_le (i : I) : Cardinal.mk (probes S U i) ≤ σ S i := by
  cases h : S.predecessor i with
  | none => simpa [probes,h] using B_card S U i
  | some j =>
    have he : probes S U i = BSet S U i ∪ ASet S U j := by
      ext x
      simp [probes,h]
    have hω : ℵ₀ ≤ σ S i := inf_σ S ⟨j,pred_lt S h⟩
    rw [he]
    exact (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hω (B_card S U i)
      ((A_card S U j).trans_eq (sigma_of_pred S h).symm))

theorem B_not_A {i j : I} {v : U.base.verts} (hb : v ∈ BSet S U i) (ha : v ∈ ASet S U j) :
    False :=
  Sum.inl_ne_inr ((congrArg Subtype.val ha).symm.trans hb)

theorem oldRaw_sound {i : I} {c : Pick S U i} {r : AllRec S U} {v : U.base.verts}
    {h : r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j} (hh : oldRaw S U c r h = some v) :
    ∃ p : BSet S U i, c.1.val (recKey S U r h) = some p ∧ p.val = v ∧
      U.label S v = U.label S (recPos S U r) := by
  unfold oldRaw at hh
  cases e : c.1.val (recKey S U r h) with
  | none => simp [e] at hh
  | some p =>
    by_cases hP : U.label S p.val = U.label S (recPos S U r)
    · have hp : p.val = v := by simpa only [e,ite_eq_left hP,Option.some.injEq] using hh
      exact ⟨p,rfl,hp,hp ▸ hP⟩
    · simp [e,hP] at hh

theorem sortedRead_sound {i : I} {c : Pick S U i} {r : AllRec S U} {v : U.base.verts}
    (h : sortedRead S U c r = some v) :
    v ∈ probes S U i ∧ v ∉ ASet S U i ∧ U.label S v = U.label S (recPos S U r) := by
  unfold sortedRead at h
  split at h <;> rename_i he
  · split at h <;> try contradiction
    have hv := Option.some.inj h
    have hpos : v ∈ ASet S U r.1 := hv ▸ r.2.2.property
    refine ⟨Or.inr ⟨r.1,he,hpos⟩,fun ha => ?_,congrArg (U.label S) hv.symm⟩
    have hj : i = r.1 := Sum.inl.inj ((congrArg Subtype.val ha).symm.trans (congrArg Subtype.val hpos))
    exact (pred_lt S he).ne hj.symm
  · split at h <;> try contradiction
    obtain ⟨p,_,hp,hl⟩ := oldRaw_sound S U h
    have hb : v ∈ BSet S U i := hp ▸ p.property
    exact ⟨Or.inl hb,B_not_A S U hb,hl⟩

theorem sortedRead_unique {i : I} {c : Pick S U i} {x y : AllRec S U} {v : U.base.verts}
    (hx : sortedRead S U c x = some v) (hy : sortedRead S U c y = some v) : x = y := by
  unfold sortedRead at hx hy
  split at hx <;> split at hy <;> rename_i he hf
  · split at hx <;> split at hy <;> try contradiction
    rename_i hX hY
    have hEntry : x.1 = y.1 := Option.some.inj (he.symm.trans hf)
    have hPos : recPos S U x = recPos S U y := (Option.some.inj hx).trans (Option.some.inj hy).symm
    have hPrev := Option.some.inj (hX.symm.trans hY)
    rcases x with ⟨j,x⟩
    rcases y with ⟨k,y⟩
    change j = k at hEntry
    subst k
    apply congrArg (fun z : Rec S U j => (⟨j,z⟩ : AllRec S U))
    apply Prod.ext ?_ (Subtype.ext hPos)
    exact (pickId S U j).injective (eq_of_heq (Sigma.mk.inj_iff.mp hPrev).2)
  · split at hx <;> split at hy <;> try contradiction
    obtain ⟨p,_,hp,_⟩ := oldRaw_sound S U hy
    have hv : recPos S U x ∈ ASet S U x.1 := x.2.2.property
    exact (B_not_A S U (hp ▸ p.property) ((Option.some.inj hx) ▸ hv)).elim
  · split at hx <;> split at hy <;> try contradiction
    obtain ⟨p,_,hp,_⟩ := oldRaw_sound S U hx
    have hv : recPos S U y ∈ ASet S U y.1 := y.2.2.property
    exact (B_not_A S U (hp ▸ p.property) ((Option.some.inj hy) ▸ hv)).elim
  · split at hx <;> split at hy <;> try contradiction
    obtain ⟨p,hp,hpv,_⟩ := oldRaw_sound S U hx
    obtain ⟨q,hq,hqv,_⟩ := oldRaw_sound S U hy
    have he : p = q := Subtype.ext (hpv.trans hqv.symm)
    exact recKey_inj S U (c.1.property hp (he.symm ▸ hq))

#print axioms sortedRead_unique
#print axioms probes_le

end
end IU.Root.TwoPosition.Sorted

namespace IU.Root.TwoPosition.Sorted
noncomputable section
open Classical RecordBank
variable {I : Type u} [LinearOrder I] (S : RecordBank.Scales I)
variable {κ : Cardinal.{u}} (U : Layered S κ)

def numberSlots := FiniteIncidence.Encoder.number U.base.graph (U.label S) U.actual_degree

def slot (x y : U.base.verts) : ℕ :=
  if h : U.base.graph.Adj x y then ((numberSlots S U).tag x ⟨y,h⟩).getD 0 else 0

theorem slot_single {x y z : U.base.verts} (h : U.label S x < ℵ₀) (hy : U.base.graph.Adj x y)
    (hz : U.base.graph.Adj x z) (he : slot S U x y = slot S U x z) : y = z := by
  unfold slot at he
  rw [dite_eq_left hy,dite_eq_left hz] at he
  exact congrArg Subtype.val ((numberSlots S U).tagInj x h he)

theorem sorted_addr_injective : Function.Injective
    (fun r : AllRec S U => (r.1,recPick S U r,recPos S U r,recPos S U r)) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  have hj : j = k := congrArg (fun z : I × AllPick S U × U.base.verts × U.base.verts => z.1) h
  subst k
  apply congrArg (fun z : Rec S U j => (⟨j,z⟩ : AllRec S U))
  apply Prod.ext
  · have hp := congrArg (fun z : I × AllPick S U × U.base.verts × U.base.verts => z.2.1) h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  · exact Subtype.ext (congrArg (fun z : I × AllPick S U × U.base.verts × U.base.verts => z.2.2.1) h)

def sortedDecoder (i : I) (c : AllPick S U) (r : AllRec S U) : Option U.base.verts :=
  if h : c.1 = i then sortedRead S U (h ▸ c.2) r else none

theorem sortedDecoder_sound {i : I} {c : AllPick S U} {r : AllRec S U} {p : U.base.verts}
    (h : sortedDecoder S U i c r = some p) :
    p ∈ probes S U i ∧ p ∉ ASet S U i ∧ U.label S p = U.label S (recPos S U r) := by
  unfold sortedDecoder at h
  split at h
  · exact sortedRead_sound S U h
  · contradiction

theorem sortedDecoder_unique {i : I} {c : AllPick S U} {r s : AllRec S U} {p : U.base.verts}
    (h : sortedDecoder S U i c r = some p) (h' : sortedDecoder S U i c s = some p) : r = s := by
  by_cases he : c.1 = i
  · exact sortedRead_unique S U (by simpa [sortedDecoder,he] using h)
      (by simpa [sortedDecoder,he] using h')
  · simp [sortedDecoder,he] at h

def sortedTable : Tables I (AllRec S U) (AllPick S U) U.base.verts where
  entry := Sigma.fst
  choice := recPick S U
  first := recPos S U
  second := recPos S U
  degree := U.label S ∘ recPos S U
  left := fun _ => U.base.graph
  right := fun _ => U.base.graph
  labLeft := fun _ => U.label S
  labRight := fun _ => U.label S
  new := ASet S U
  oldProbe := probes S U
  bound := σ S
  readOld := sortedDecoder S U
  address_inj := sorted_addr_injective S U
  first_new := fun r => r.2.2.property
  left_label := fun _ => rfl
  right_label := fun _ => rfl
  left_degree := fun _ => U.actual_degree
  right_degree := fun _ => U.actual_degree
  old_not_new := fun _ h => (sortedDecoder_sound S U h).2.1
  old_label := fun _ h => (sortedDecoder_sound S U h).2.2
  old_unique := fun _ _ hx hy => sortedDecoder_unique S U hx hy
  leftSlot := fun _ => slot S U
  rightSlot := fun _ => slot S U
  rightSlot_unique := slot_single S U

theorem sorted_picksAt (i : I) : Cardinal.mk (ChoicesAt (sortedTable S U) i) ≤ Cardinal.mk (Pick S U i) := by
  let f (c : ChoicesAt (sortedTable S U) i) : Pick S U i := by
    have eq : c.val.1 = i := by
      obtain ⟨r,hj,hr⟩ := c.property
      exact (congrArg Sigma.fst hr).symm ▸ hj
    exact eq ▸ c.val.2
  apply Cardinal.mk_le_of_injective (f := f)
  intro a b h
  apply Subtype.ext
  obtain ⟨r,hr,he⟩ := a.property
  obtain ⟨s,hs,hf⟩ := b.property
  rcases a with ⟨⟨j,p⟩,ha⟩
  rcases b with ⟨⟨k,q⟩,hb⟩
  have ep : j = i := (congrArg Sigma.fst he).symm.trans hr
  have eq : k = i := (congrArg Sigma.fst hf).symm.trans hs
  subst j
  subst k
  exact congrArg (fun z => Sigma.mk i z : Pick S U i → AllPick S U) h

theorem sorted_firstAt (i : I) :
    Cardinal.mk ((sortedTable S U).first '' {x | (sortedTable S U).entry x = i}) ≤ S.t i := by
  let f (x : (sortedTable S U).first '' {x | (sortedTable S U).entry x = i}) : ASet S U i :=
    ⟨x.val, by obtain ⟨r,hr,hx⟩ := x.property; exact hx ▸ (hr ▸ r.2.2.property)⟩
  exact (Cardinal.mk_le_of_injective (f := f)
    (fun _ _ h => Subtype.ext (congrArg (fun z : ASet S U i => z.val) h))).trans (A_card S U i)

theorem sorted_schedule_cap : ScheduleCaps (sortedTable S U) :=
  ⟨fun _ => index_le_σ S,fun _ => inf_σ S,
    fun i => (sorted_picksAt S U i).trans (picks_gate S U i),probes_le S U⟩

def sorted_size_cap (hI : Cardinal.mk I ≤ κ) (ht : ∀ i, S.t i ≤ κ) :
    SizeCaps (sortedTable S U) κ :=
  ⟨S.t,hI,inf_t S,ht,fun i => (sorted_picksAt S U i).trans (picks_le S U i),
    sorted_firstAt S U,sorted_firstAt S U⟩

def sortedHost (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) (ht : ∀ i, S.t i ≤ κ) : CappedGraph κ := by
  let T := sortedTable S U
  let H := GraphCode.ofGraph (host T) (record_size_le T hκ (sorted_size_cap S U hI ht))
  let iso := GraphCode.normalIso (host T) (record_size_le T hκ (sorted_size_cap S U hI ht))
  exact ⟨H,fun x => (valency_iso iso.symm x).trans_lt
    (capped_host T (sorted_schedule_cap S U) (fun r => U.label_lt S (recPos S U r)) (iso.symm x))⟩

#print axioms sortedHost

end
end IU.Root.TwoPosition.Sorted

namespace IU.Root.TwoPosition.Sorted
noncomputable section
open Classical RecordBank
variable {I : Type u} [LinearOrder I] (S : RecordBank.Scales I)
variable {κ : Cardinal.{u}} (U : Layered S κ) (G : Guest S)

structure QueryEmbedding where
  f : query S G ↪g U.base.graph
  label : ∀ x, U.label S (f x) = d S G (original S G x)
  color : ∀ x, U.color (f x) = sort S G x

variable (E : QueryEmbedding S U G)

def mainPos (x : G.V) : ASet S U (G.enter x) :=
  ⟨E.f (Sum.inl x),E.color (Sum.inl x)⟩

def portPos (i : I) (x : Far S G i) : BSet S U i :=
  ⟨E.f (Sum.inr ⟨i,x⟩),congrArg Subtype.val (E.color _)⟩

def putRec (x : G.V) (h : Pick S U (G.enter x)) : AllRec S U :=
  ⟨G.enter x,h,mainPos S U G E x⟩

theorem putRec_pos (x : G.V) (h : Pick S U (G.enter x)) :
    recPos S U (putRec S U G E x h) = E.f (Sum.inl x) := rfl

theorem putRec_inj {x y : G.V} {h : Pick S U (G.enter x)} {h' : Pick S U (G.enter y)}
    (he : putRec S U G E x h = putRec S U G E y h') : x = y :=
  Sum.inl.inj (E.f.injective (congrArg (recPos S U) he))

abbrev PickHistory (i : I) := ∀ j, j < i → Pick S U j

def farKey {i : I} (h : PickHistory S U i) : Far S G i ↪ OlderId S i :=
  ⟨fun x => recKey S U (putRec S U G E x.val (h _ x.property.1)) x.property,
    fun _ _ he => Subtype.ext (putRec_inj S U G E (recKey_inj S U he))⟩

def farPos (i : I) : Far S G i ↪ BSet S U i :=
  ⟨portPos S U G E i,by
    intro x y he
    have hs : (⟨i,x⟩ : Σ j, Far S G j) = ⟨i,y⟩ :=
      Sum.inr.inj (E.f.injective (congrArg (fun p : BSet S U i => p.val) he))
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2⟩

def oldPick {i : I} (h : PickHistory S U i) : Pinj (OlderId S i) (BSet S U i) :=
  along (farKey S U G E h) (farPos S U G E i)

def priorPick {i : I} (h : PickHistory S U i) : Option (PrevKey S i) :=
  if hx : ∃ j, S.predecessor i = some j then
    some ⟨⟨hx.choose,hx.choose_spec⟩,pickId S U hx.choose (h hx.choose (pred_lt S hx.choose_spec))⟩
  else none

theorem priorPick_at {i j : I} (h : PickHistory S U i) (hp : S.predecessor i = some j) :
    priorPick S U h = some ⟨⟨j,hp⟩,pickId S U j (h j (pred_lt S hp))⟩ := by
  unfold priorPick
  let hx : ∃ k, S.predecessor i = some k := ⟨j,hp⟩
  rw [dite_eq_left hx]
  have he : hx.choose = j := Option.some.inj (hx.choose_spec.symm.trans hp)
  exact congrArg (fun k : {k : I // S.predecessor i = some k} =>
    some (⟨k,pickId S U k.val (h k.val (pred_lt S k.property))⟩ : PrevKey S i)) (Subtype.ext he)

def selectedPick : (i : I) → Pick S U i :=
  S.inf_ord.fix (fun _ h => (oldPick S U G E h,priorPick S U h))

theorem selectedPick_eq (i : I) :
    selectedPick S U G E i =
      (oldPick S U G E (fun j _ => selectedPick S U G E j),priorPick S U (fun j _ => selectedPick S U G E j)) :=
  S.inf_ord.fix_eq _ _

def sortedEmbedding : G.V ↪ AllRec S U :=
  ⟨fun x => putRec S U G E x (selectedPick S U G E (G.enter x)),fun _ _ h => putRec_inj S U G E h⟩

theorem sortedRead_at_prev {i : I} (x : G.V) (hp : S.predecessor i = some (G.enter x)) :
    sortedRead S U (selectedPick S U G E i) (sortedEmbedding S U G E x) =
      some (mainPos S U G E x).val := by
  have h : (selectedPick S U G E i).2 =
    some (prevKey S U (sortedEmbedding S U G E x) hp) := by
    rw [selectedPick_eq S U G E i]
    exact priorPick_at S U (fun j _ => selectedPick S U G E j) hp
  unfold sortedRead
  rw [dite_eq_left (show S.predecessor i = some (sortedEmbedding S U G E x).1 from hp),ite_eq_left h]
  rfl

theorem sortedRead_at_far {i : I} (x : Far S G i) :
    sortedRead S U (selectedPick S U G E i) (sortedEmbedding S U G E x.val) =
      some (portPos S U G E i x).val := by
  have hh : S.predecessor i ≠ some (sortedEmbedding S U G E x.val).1 :=
    fun h => (lt_irrefl _) (x.property.2 _ h)
  have heq : (selectedPick S U G E i).1.val
      (recKey S U (sortedEmbedding S U G E x.val) x.property) =
      some (portPos S U G E i x) := by
    rw [selectedPick_eq S U G E i]
    exact along_apply (farKey S U G E (fun j _ => selectedPick S U G E j)) (farPos S U G E i) x
  unfold sortedRead
  rw [dite_eq_right hh,dite_eq_left (show (sortedEmbedding S U G E x.val).1 < i ∧
    ∀ j, S.predecessor i = some j → (sortedEmbedding S U G E x.val).1 < j from x.property)]
  unfold oldRaw
  rw [heq]
  have h : U.label S (portPos S U G E i x).val = U.label S (recPos S U (sortedEmbedding S U G E x.val)) :=
    (E.label (Sum.inr ⟨i,x⟩)).trans (E.label (Sum.inl x.val)).symm
  exact ite_eq_left h

theorem prior_or_far {i : I} {x : G.V} (hx : G.enter x < i) :
    S.predecessor i = some (G.enter x) ∨ ∀ j, S.predecessor i = some j → G.enter x < j := by
  by_cases h : S.predecessor i = some (G.enter x)
  · exact Or.inl h
  · exact Or.inr fun j hp => lt_of_le_of_ne
      (S.succ_noBetween j _ ((S.pred_spec.mp hp) ▸ hx)) (fun e => h (e.symm ▸ hp))

theorem new_near {x y : G.V} (hN : near S (G.enter x) (G.enter y)) :
    U.base.graph.Adj (mainPos S U G E x).val (mainPos S U G E y).val ↔ G.G.Adj x y :=
  E.f.map_adj_iff.trans (and_iff_left hN)

theorem new_far {y : G.V} (x : Far S G (G.enter y)) :
    U.base.graph.Adj (portPos S U G E (G.enter y) x).val (mainPos S U G E y).val ↔ G.G.Adj x.val y :=
  E.f.map_adj_iff.trans (and_iff_left rfl)

theorem decoder_at_main {x y : G.V} :
    sortedDecoder S U (G.enter y) (recPick S U (sortedEmbedding S U G E y)) (sortedEmbedding S U G E x) =
      sortedRead S U (selectedPick S U G E (G.enter y)) (sortedEmbedding S U G E x) := by
  unfold sortedDecoder
  split <;> rename_i he
  · rfl
  · exact (he rfl).elim

theorem sorted_later_exists {x y : G.V} (hx : G.enter x < G.enter y) (he : G.G.Adj x y) :
    ∃ p, sortedDecoder S U (G.enter y) (recPick S U (sortedEmbedding S U G E y)) (sortedEmbedding S U G E x) =
      some p ∧ U.base.graph.Adj p (mainPos S U G E y).val := by
  rw [decoder_at_main S U G E]
  rcases prior_or_far S G hx with (hp|hf)
  · exact ⟨_,sortedRead_at_prev S U G E x hp,
      (new_near S U G E (.inr (.inl (S.pred_spec.mp hp)))).mpr he⟩
  · exact ⟨_,sortedRead_at_far S U G E ⟨x,hx,hf⟩,
      (new_far S U G E ⟨x,hx,hf⟩).mpr he⟩

theorem sorted_later_sound {x y : G.V} (hx : G.enter x < G.enter y) {p : U.base.verts}
    (hr : sortedDecoder S U (G.enter y) (recPick S U (sortedEmbedding S U G E y)) (sortedEmbedding S U G E x) =
      some p) (he : U.base.graph.Adj p (mainPos S U G E y).val) : G.G.Adj x y := by
  rw [decoder_at_main S U G E] at hr
  rcases prior_or_far S G hx with (hp|hf)
  · have e := Option.some.inj (hr.symm.trans (sortedRead_at_prev S U G E x hp))
    exact (new_near S U G E (.inr (.inl (S.pred_spec.mp hp)))).mp (e ▸ he)
  · have e := Option.some.inj (hr.symm.trans (sortedRead_at_far S U G E ⟨x,hx,hf⟩))
    exact (new_far S U G E ⟨x,hx,hf⟩).mp (e ▸ he)

theorem sortedPlacement : Placement (sortedTable S U) G.G (sortedEmbedding S U G E) where
  degree_eq := fun x => (E.label (Sum.inl x)).symm
  same_choice := by
    intro x y h
    change G.enter x = G.enter y at h
    change (⟨G.enter x,selectedPick S U G E (G.enter x)⟩ : AllPick S U) =
      ⟨G.enter y,selectedPick S U G E (G.enter y)⟩
    exact congrArg (fun i => (⟨i,selectedPick S U G E i⟩ : AllPick S U)) h
  same_first := fun h => new_near S U G E (Or.inl h)
  same_second := fun h => (new_near S U G E (Or.inl h)).mpr
  same_incidence := fun _ _ _ => rfl
  later_first_sound := fun h hr he => sorted_later_sound S U G E h hr he
  later_first_complete := fun h he => sorted_later_exists S U G E h he
  later_active := fun {_ _} h he => (G.gate he h).trans_eq (E.label (Sum.inl _)).symm
  later_second := by
    intro x y h he
    obtain ⟨p,hp,ha⟩ := sorted_later_exists S U G E h he
    have hh := sortedDecoder_sound S U hp
    exact ⟨p,hh.1,hh.2.2,ha⟩

#print axioms sortedPlacement

end
end IU.Root.TwoPosition.Sorted

namespace IU.Root.TwoPosition.Sorted
noncomputable section
open Classical RecordBank
variable {I : Type u} [LinearOrder I] (S : RecordBank.Scales I)
variable {κ : Cardinal.{u}} (U : Layered S κ) (G : Guest S)

section QueryNormalization
variable (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) (hV : Cardinal.mk G.V ≤ κ)
variable (hD : ∀ x, d S G x < κ)

def queryCode : Layered S κ :=
  Layered.fromRaw S (query S G) (requests_small S G hκ hI hV)
    (d S G ∘ original S G) (fun x => hD (original S G x))
    (sort S G) (queries_color S G) (query_degree S G) (fun h => query_fits S G h)

def queryIso : query S G ≃g (queryCode S G hκ hI hV hD).base.graph :=
  Layered.fromRawIso S _ (requests_small S G hκ hI hV)
    (d S G ∘ original S G) (fun x => hD (original S G x))
    (sort S G) (queries_color S G) (query_degree S G) (fun h => query_fits S G h)

theorem queryIso_label (x : Requests S G) :
    (queryCode S G hκ hI hV hD).label S (queryIso S G hκ hI hV hD x) = d S G (original S G x) :=
  Layered.fromRaw_label S _ (requests_small S G hκ hI hV)
    (d S G ∘ original S G) (fun x => hD (original S G x))
    (sort S G) (queries_color S G) (query_degree S G) (fun h => query_fits S G h) x

theorem queryIso_color (x : Requests S G) :
    (queryCode S G hκ hI hV hD).color (queryIso S G hκ hI hV hD x) = sort S G x :=
  Layered.fromRaw_color S _ (requests_small S G hκ hI hV)
    (d S G ∘ original S G) (fun x => hD (original S G x))
    (sort S G) (queries_color S G) (query_degree S G) (fun h => query_fits S G h) x

theorem queryEmb_of_le (h : queryCode S G hκ hI hV hD ≤ U) :
    Nonempty (QueryEmbedding S U G) := by
  obtain ⟨f,hl,hc⟩ := h
  exact ⟨⟨f.comp (queryIso S G hκ hI hV hD).toEmbedding,
    fun x => (hl _).trans (queryIso_label S G hκ hI hV hD x),
    fun x => (hc _).trans (queryIso_color S G hκ hI hV hD x)⟩⟩

end QueryNormalization

theorem exact_in_sortedHost (E : QueryEmbedding S U G)
    (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) (ht : ∀ i, S.t i ≤ κ) :
    ∃ f : G.G ↪g (sortedHost S U hκ hI ht).val.graph,
      PreservesValency G.G (sortedHost S U hκ hI ht).val.graph f := by
  let T := sortedTable S U
  let f := (sortedPlacement S U G E).embedding T
  let b := record_size_le T hκ (sorted_size_cap S U hI ht)
  let iso := GraphCode.normalIso (host T) b
  refine ⟨iso.toEmbedding.comp f,fun x => ?_⟩
  exact (exact_after_placement T (sorted_schedule_cap S U) f
    (sortedPlacement S U G E).degree_eq x).trans (valency_iso iso (f x))

theorem sorted_host_receives [Nonempty I] (hκ : κ.IsSingular) (ht : ∀ i, S.t i < κ)
    (hc : (⨆ i, S.t i) = κ) (hI : Cardinal.mk I ≤ κ) (X : CappedGraph κ)
    (h : queryCode S (guestOfCapped S hκ ht hc X) hκ.aleph0_le hI X.val.cardVertsLe X.property ≤ U) :
    UnrootedValMode false X.val (sortedHost S U hκ.aleph0_le hI (fun i => (ht i).le)).val := by
  obtain ⟨Q⟩ := queryEmb_of_le S U (guestOfCapped S hκ ht hc X)
    hκ.aleph0_le hI X.val.cardVertsLe X.property h
  obtain ⟨f,hf⟩ := exact_in_sortedHost S U (guestOfCapped S hκ ht hc X) Q hκ.aleph0_le hI
    (fun i => (ht i).le)
  exact ⟨f,hf,fun h => Bool.noConfusion h⟩

variable {S U G} in
theorem capped_number_le_of_cover {c : Cardinal.{u}} (h : StrongReflection.GlobalCappedCover κ c) :
    StrongReflection.cappedValencyNumber κ ≤ c :=
  csInf_le (OrderBot.bddBelow _) h

theorem sorted_upper [Nonempty I] (hκ : κ.IsSingular) (ht : ∀ i, S.t i < κ)
    (hc : (⨆ i, S.t i) = κ) (hI : Cardinal.mk I ≤ κ) :
    StrongReflection.cappedValencyNumber κ ≤ rootLoss κ (Order.cof (Layered S κ)) := by
  obtain ⟨F,hcF,hm⟩ := Order.exists_cof_eq (Layered S κ)
  let H (B : F) := sortedHost S B.val hκ.aleph0_le hI (fun i => (ht i).le)
  have hl (X : CappedGraph κ) : ∃ B : F, UnrootedValMode false X.val (H B).val := by
    let q := queryCode S (guestOfCapped S hκ ht hc X) hκ.aleph0_le hI X.val.cardVertsLe X.property
    obtain ⟨B,hB,he⟩ := hcF q
    exact ⟨⟨B,hB⟩,sorted_host_receives S B hκ ht hc hI X he⟩
  by_cases hp : Order.cof (Layered S κ) ≤ κ
  · rw [rootLoss,ite_eq_left hp]
    let K := poolHost hκ.aleph0_le H (hm.trans_le hp)
    exact (global_one_of_host K (fun X => by
      obtain ⟨B,hB⟩ := hl X
      exact unrootedValMode_trans hB (intoPoolHost hκ.aleph0_le H (hm.trans_le hp) false B))).le
  · rw [rootLoss,ite_eq_right hp]
    apply capped_number_le_of_cover
    refine ⟨Set.range H,Cardinal.mk_range_le.trans_eq hm,fun X => ?_⟩
    obtain ⟨B,hB⟩ := hl X
    exact ⟨H B,⟨B,rfl⟩,hB⟩

theorem uni_val_sorted [Nonempty I] (hκ : κ.IsSingular) (ht : ∀ i, S.t i < κ)
    (hc : (⨆ i, S.t i) = κ) {χ : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) (hχκ : χ < κ)
    (htwo : (2 : Cardinal.{u}) ^ χ ≤ κ) (hI : Cardinal.mk I ≤ χ) :
    StrongReflection.cappedValencyNumber κ = rootLoss κ (Order.cof (Layered S κ)) := by
  apply le_antisymm (sorted_upper S hκ ht hc (hI.trans hχκ.le))
  apply (rootLoss_le_iff hκ.aleph0_le).mpr
  refine ⟨?_,sorted_lower S hχ hχκ htwo hI ht (StrongReflection.cappedValency_at_number κ)⟩
  let e : GraphCode κ := ⟨∅,⊥⟩
  let g : CappedGraph κ := ⟨e,fun x => (Set.notMem_empty _ x.property).elim⟩
  obtain ⟨F,hF,hcover⟩ := StrongReflection.cappedValency_at_number κ
  obtain ⟨H,hH,_⟩ := hcover g
  exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨H,hH⟩⟩)).trans hF

#print axioms sorted_upper
#print axioms uni_val_sorted

end
end IU.Root.TwoPosition.Sorted
