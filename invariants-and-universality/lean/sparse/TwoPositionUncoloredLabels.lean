module
public import TwoPositionColoredCandidates
public import ExactPadding

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.UncoloredLabels
open ColorReadout ExactPadding
noncomputable section


abbrev pointOrd {κ : Cardinal.{u}} (x : κ.ord.ToType) := (Ordinal.ToType.toOrd x).val
def High (κ t : Cardinal.{u}) :=
  {p : κ.ord.ToType // t < (pointOrd p).card ∧ (pointOrd p).card.ord = pointOrd p}

def High.degree {κ t : Cardinal.{u}} (x : High κ t) : Cardinal.{u} := (pointOrd x.val).card

theorem High.beyond {κ t : Cardinal.{u}} (x : High κ t) : t < x.degree := x.property.1
theorem High.below {κ t : Cardinal.{u}} (x : High κ t) : x.degree < κ :=
  Cardinal.lt_ord.mp (Ordinal.ToType.toOrd x.val).property

theorem High.degree_injective {κ t : Cardinal.{u}} : Function.Injective (High.degree (κ := κ) (t := t)) := by
  intro x y h
  apply Subtype.ext
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  exact x.property.2.symm.trans ((congrArg Cardinal.ord h).trans y.property.2)

def High.name {κ t : Cardinal.{u}} (d : Cardinal.{u}) (h : t < d) (hκ : d < κ) :
    High κ t := by
  let p : κ.ord.ToType := Ordinal.ToType.mk ⟨d.ord,Cardinal.ord_lt_ord.mpr hκ⟩
  have hp : pointOrd p = d.ord :=
    congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
  exact ⟨p,by rw [hp,Cardinal.card_ord]; exact ⟨h,rfl⟩⟩

@[simp] theorem High.name_degree {κ t : Cardinal.{u}} (d : Cardinal.{u}) (h : t < d) (hκ : d < κ) :
    (High.name d h hκ).degree = d := by
  let q : Set.Iio κ.ord := ⟨d.ord,Cardinal.ord_lt_ord.mpr hκ⟩
  change (Ordinal.ToType.toOrd (Ordinal.ToType.mk q)).val.card = d
  exact (congrArg (fun p : Set.Iio κ.ord => p.val.card)
    (Ordinal.ToType.mk.symm_apply_apply q)).trans (Cardinal.card_ord d)


variable {V : Type u} (G : SimpleGraph V) {κ t : Cardinal.{u}} (d : V → Cardinal.{u})
  (hdκ : ∀ x, d x < κ)

def highColor (x : V) : Option (High κ t) := by
  classical
  exact if h : t < d x then some (High.name (d x) h (hdκ x)) else none

variable (P : Type u)

abbrev Raw := CodeVertex V (Option (High κ t)) P

def isOrig : Raw (V := V) (κ := κ) (t := t) P → Prop
  | some (.inl _) => True
  | _ => False

def dummy : Raw (V := V) (κ := κ) (t := t) P := vMarker none

def bare : SimpleGraph (Raw (V := V) (κ := κ) (t := t) P) where
  Adj x y := (code (P := P) G (highColor (t := t) d hdκ)).Adj x y ∧
    ¬ (isOrig P x ∧ y = dummy P) ∧ ¬ (isOrig P y ∧ x = dummy P)
  symm.symm := by
    intro x y h
    exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl := fun x h => h.1.ne rfl

def old : G ↪g bare (t := t) G d hdκ P where
  toEmbedding := (vOrigIn (P := P) G (highColor (t := t) d hdκ)).toEmbedding
  map_rel_iff' := by
    intro x y
    refine ⟨fun h => h.1,fun h => ⟨h,fun z => ?_,fun z => ?_⟩⟩
    · exact Sum.inl_ne_inr (Option.some.inj z.2)
    · exact Sum.inl_ne_inr (Option.some.inj z.2)

theorem node_high_bits (x : V) (b : High κ t) :
    (bare (t := t) G d hdκ P).Adj (old (t := t) G d hdκ P x) (vMarker (some b)) ↔ d x = b.degree := by
  classical
  constructor
  · intro h
    have he : some (some b) = some (highColor (t := t) d hdκ x) := congrArg some h.1
    unfold highColor at he
    split at he
    · simpa using (congrArg High.degree (Option.some.inj (Option.some.inj he))).symm
    · exact (Option.some_ne_none _ (Option.some.inj he)).elim
  · intro he
    have hh : t < d x := he.symm ▸ b.beyond
    refine ⟨?_,fun h => ?_,fun h => ?_⟩
    · change some b = highColor (t := t) d hdκ x
      unfold highColor
      rw [dite_eq_left hh]
      exact congrArg some (High.degree_injective (by simpa using he.symm))
    · have eq := Option.some.inj h.2
      exact Option.some_ne_none _ (Sum.inl.inj (Sum.inr.inj eq))
    · exact h.1

theorem old_small_star (x : V) (hx : d x ≤ t) :
    valency (bare (t := t) G d hdκ P) (old (t := t) G d hdκ P x) = valency G x := by
  classical
  let e := old (t := t) G d hdκ P
  apply (Cardinal.mk_congr (Equiv.ofBijective (e.mapNeighborSet x)
    ⟨(e.mapNeighborSet x).injective,?_⟩)).symm
  rintro ⟨(_|(y|(b|p))),hy⟩
  · exact hy.1.elim
  · exact ⟨⟨y,hy.1⟩,rfl⟩
  · have hb : b = highColor (t := t) d hdκ x := hy.1
    unfold highColor at hb
    rw [dite_eq_right (not_lt_of_ge hx)] at hb
    subst b
    exact (hy.2.1 ⟨trivial,rfl⟩).elim
  · exact hy.1.elim

def desired (χ : Cardinal.{u}) : Raw (V := V) (κ := κ) (t := t) P → Cardinal.{u}
  | none => χ
  | some (.inl x) => min (d x) t
  | some (.inr _) => t

theorem bare_size (ht : ℵ₀ ≤ t) (hV : Cardinal.mk V ≤ t)
    (hΓ : Cardinal.mk (High κ t) ≤ t) (hP : Cardinal.mk P ≤ t) :
    Cardinal.mk (Raw (V := V) (κ := κ) (t := t) P) ≤ t := by
  have hO : Cardinal.mk (Option (High κ t)) ≤ t := by
    rw [Cardinal.mk_option]
    exact (add_le_add hΓ le_rfl).trans_eq (Cardinal.add_one_eq ht)
  exact code_card ht hV hO hP

theorem bare_bounds {χ : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) (hχt : χ ≤ t)
    (hV : Cardinal.mk V ≤ t) (hΓ : Cardinal.mk (High κ t) ≤ χ) (hP : Cardinal.mk P ≤ χ)
    (hd : ∀ x, valency G x ≤ d x) : ∀ v, valency (bare (t := t) G d hdκ P) v ≤ desired (V := V) (κ := κ) (t := t) d P χ v := by
  classical
  have hSize := bare_size (κ := κ) P (hχ.trans hχt) hV (hΓ.trans hχt) (hP.trans hχt)
  have hu (v : Raw (V := V) (κ := κ) (t := t) P) :
      valency (bare (t := t) G d hdκ P) v ≤ t := (Cardinal.mk_subtype_le _).trans hSize
  rintro (_|(x|y))
  · have h₁ : valency (bare (t := t) G d hdκ P) none ≤
        valency (code (P := P) G (highColor (t := t) d hdκ)) none :=
      Cardinal.mk_le_mk_of_subset (fun _ h => h.1)
    have hOpt : Cardinal.mk (Option (High κ t)) ≤ χ := by
      rw [Cardinal.mk_option]
      exact (add_le_add hΓ le_rfl).trans_eq (Cardinal.add_one_eq hχ)
    apply h₁.trans
    apply (Cardinal.mk_le_of_injective (centerStar (P := P) G (highColor (t := t) d hdκ)).injective).trans
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact Cardinal.add_le_of_le hχ hOpt hP
  · change valency (bare (t := t) G d hdκ P) (old (t := t) G d hdκ P x) ≤ min (d x) t
    by_cases hx : d x ≤ t
    · rw [min_eq_left hx,old_small_star G d hdκ P x hx]
      exact hd x
    · exact (hu _).trans_eq (min_eq_right (le_of_not_ge hx)).symm
  · exact hu _

theorem desired_le {χ : Cardinal.{u}} (hχt : χ ≤ t)
    (v : Raw (V := V) (κ := κ) (t := t) P) :
    desired (V := V) (κ := κ) (t := t) d P χ v ≤ t := by
  rcases v with (_|(x|y))
  · exact hχt
  · exact min_le_right _ _
  · exact le_rfl

section Decode
variable {W : Type u} (H : SimpleGraph W)

def HighPlacement (κ t χ : Cardinal.{u}) :=
  LocatedMarkers H (valency H) χ (fun _ : High κ t => t)

variable {χ : Cardinal.{u}} (a : HighPlacement H κ t χ)

def retained : Set W := {x | x ≠ a.1.val ∧ x ∉ Set.range (fun b => (a.2.val b).val)}

def rebuiltLabel (x : retained H a) : Cardinal.{u} := by
  classical
  exact if h : ∃! b : High κ t, H.Adj x.val (a.2.val b).val then h.exists.choose.degree
    else valency H x.val

theorem rebuilt_label_lt (htκ : t < κ) (hSize : Cardinal.mk W ≤ t) (x : retained H a) :
    rebuiltLabel H a x < κ := by
  unfold rebuiltLabel
  split
  · rename_i h
    exact h.exists.choose.below
  · exact ((Cardinal.mk_subtype_le _).trans hSize).trans_lt htκ

theorem rebuilt_actual_degree (hSize : Cardinal.mk W ≤ t) (x : retained H a) :
    valency (H.induce (retained H a)) x ≤ rebuiltLabel H a x := by
  have hm := Cardinal.mk_le_of_injective ((SimpleGraph.Embedding.induce (G := H) (retained H a)).mapNeighborSet x).injective
  unfold rebuiltLabel
  split
  · rename_i h
    exact hm.trans (((Cardinal.mk_subtype_le _).trans hSize).trans h.exists.choose.beyond.le)
  · exact hm

theorem low_readback (x : retained H a) (h : ∀ b : High κ t, ¬H.Adj x.val (a.2.val b).val) :
    rebuiltLabel H a x = valency H x.val := by
  classical
  unfold rebuiltLabel
  exact dite_eq_right (fun hh => h hh.exists.choose hh.exists.choose_spec)

theorem high_readback (x : retained H a) (b : High κ t)
    (h : ∀ y, H.Adj x.val (a.2.val y).val ↔ y = b) : rebuiltLabel H a x = b.degree := by
  classical
  unfold rebuiltLabel
  have he : ∃! y, H.Adj x.val (a.2.val y).val := ⟨b,(h b).mpr rfl,fun _ hy => (h _).mp hy⟩
  rw [dite_eq_left he]
  exact congrArg High.degree ((h _).mp he.exists.choose_spec)

end Decode

/-- Exact first pass of Lemma 17.5.3. The hypothesis on the high-label
palette is the size property supplied by the printed χ=|α|+ℵ₀. -/
theorem label_universal_from_exact_valency {κ t χ : Cardinal.{u}} (hχ : ℵ₀ ≤ χ)
    (hχt : (2 : Cardinal.{u}) ^ χ ≤ t) (_htκ : t < κ)
    (hHi : Cardinal.mk (High κ t) ≤ χ)
    (B : GraphCode t)
    (hB : ∀ A : GraphCode t, ∃ f : A.graph ↪g B.graph, PreservesValency A.graph B.graph f) :
    ∃ H : GraphCode t, ∃ lab : H.verts → Cardinal.{u}, LabelUniversal H.graph lab κ t := by
  classical
  let H := B.graph
  let J := HighPlacement H κ t χ
  have hχt' : χ ≤ t := (Cardinal.cantor χ).le.trans hχt
  have ht : ℵ₀ ≤ t := hχ.trans hχt'
  let S (a : J) := retained H a
  let F (a : J) := H.induce (S a)
  let Y := sigmaGraph F
  have hJ : Cardinal.mk J ≤ t := placements_at_most_t H (valency H) χ t _ hχ hχt B.cardVertsLe hHi (fun _ => le_rfl)
  have hY : Cardinal.mk (Σ a:J,S a) ≤ t := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ _ (fun a => (Cardinal.mk_subtype_le (S a)).trans B.cardVertsLe)).trans
      (by rw [Cardinal.sum_const']; exact (mul_le_mul' hJ le_rfl).trans_eq (Cardinal.mul_eq_self ht))
  let Z := GraphCode.ofGraph Y hY
  let iso := GraphCode.normalIso Y hY
  let L (z : Z.verts) := rebuiltLabel H (iso.symm z).1 (iso.symm z).2
  refine ⟨Z,L,⟨Z.cardVertsLe,fun z => ?_,?_⟩⟩
  · have hr := valency_iso iso.symm z
    have hr' := sigmaGraphIn_valency F (iso.symm z).1 (iso.symm z).2
    change valency (F (iso.symm z).1) (iso.symm z).2 = valency Y (iso.symm z) at hr'
    exact (hr.trans hr'.symm).trans_le (rebuilt_actual_degree H _ B.cardVertsLe _)
  · intro X G d hX hd hdκ
    let P := χ.out
    have hP : Cardinal.mk P ≤ χ := (Cardinal.mk_out χ).le
    let G' := bare (t := t) G d hdκ P
    let D := desired (V := X) (κ := κ) (t := t) d P χ
    obtain ⟨A,k,hk⟩ := pad_to_degrees G' D ht
      (bare_size (κ := κ) P ht hX (hHi.trans hχt') (hP.trans hχt'))
      (desired_le d P hχt') (bare_bounds G d hdκ P hχ hχt' hX hHi hP hd)
    obtain ⟨u,hu⟩ := hB A
    let e := u.comp k
    have he (x : Raw (V := X) (κ := κ) (t := t) P) : valency H (e x) = D x :=
      (hu (k x)).symm.trans (hk x)
    let m : High κ t ↪ H.neighborSet (e none) :=
      ⟨fun b => ⟨e (vMarker (some b)),e.toHom.map_adj
          (show G'.Adj none (vMarker (some b)) from ⟨trivial,fun h => h.1,fun h => h.1⟩)⟩,
        fun a b h => Option.some.inj (Sum.inl.inj (Sum.inr.inj (Option.some.inj
          (e.injective (congrArg Subtype.val h)))))⟩
    let a : J := ⟨⟨e none,he none⟩,m,fun b => (he (vMarker (some b))).le⟩
    let g := e.comp (old (t := t) G d hdκ P)
    let f (x : X) : S a := ⟨g x,fun h => Option.some_ne_none _ (e.injective h),by
      rintro ⟨b,hb⟩
      exact Sum.inr_ne_inl (Option.some.inj (e.injective hb))⟩
    let f' : G ↪g F a := ⟨⟨f,fun _ _ h => g.injective (congrArg Subtype.val h)⟩,g.map_adj_iff⟩
    let out := iso.toEmbedding.comp ((sigmaGraphIn F a).comp f')
    refine ⟨out,fun x => ?_⟩
    have hR : L (out x) = rebuiltLabel H a (f x) := by
      change rebuiltLabel H (iso.symm (iso ⟨a,f x⟩)).1
        (iso.symm (iso ⟨a,f x⟩)).2 = _
      rw [iso.symm_apply_apply]
    rw [hR]
    by_cases h : t < d x
    · let b : High κ t := High.name (d x) h (hdκ x)
      have hEq (y : High κ t) : H.Adj (f x).val (a.2.val y).val ↔ y = b :=
        e.map_adj_iff.trans ((node_high_bits G d hdκ P x y).trans
          ⟨fun eq => High.degree_injective (eq.symm.trans (High.name_degree _ h _).symm),fun eq => ((congrArg High.degree eq).trans (High.name_degree _ h _)).symm⟩)
      exact (high_readback H a (f x) b hEq).trans (High.name_degree _ h _)
    · have hN (b : High κ t) : ¬ H.Adj (f x).val (a.2.val b).val := fun hh =>
        h (((node_high_bits G d hdκ P x b).mp (e.map_adj_iff.mp hh)).symm ▸ b.beyond)
      exact (low_readback H a (f x) hN).trans
        ((he (vOrig x)).trans (min_eq_left (le_of_not_gt h)))

#print axioms label_universal_from_exact_valency

/-- The high-label palette has the exact printed cardinal control:
every high infinite degree below aleph α is named by an ordinal below α. -/
theorem high_palette_at_aleph (α : Ordinal.{u}) {t : Cardinal.{u}} (ht : ℵ₀ ≤ t) :
    Cardinal.mk (High (ℵ_ α) t) ≤ α.card := by
  have hName (x : High (ℵ_ α) t) : ∃ β : Ordinal.{u}, ℵ_ β = x.degree :=
    Cardinal.mem_range_aleph_iff.mpr (ht.trans x.beyond.le)
  let e (x : High (ℵ_ α) t) : α.ToType := Ordinal.ToType.mk
    ⟨(hName x).choose,Cardinal.aleph_lt_aleph.mp ((hName x).choose_spec.trans_lt x.below)⟩
  have hE : Function.Injective e := by
    intro x y h
    have he := congrArg (fun z : α.ToType => (Ordinal.ToType.toOrd z).val) h
    have hN : (hName x).choose = (hName y).choose := by
      simpa only [e,Ordinal.ToType.mk.symm_apply_apply] using he
    exact High.degree_injective ((hName x).choose_spec.symm.trans
      ((congrArg Cardinal.aleph hN).trans (hName y).choose_spec))
  exact (Cardinal.mk_le_of_injective hE).trans_eq (Cardinal.mk_toType α)

theorem label_universal_on_aleph_from_exact_valency (α : Ordinal.{u}) (t : Cardinal.{u})
    (h : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) ≤ t) (hκ : t < ℵ_ α)
    (B : GraphCode t)
    (hB : ∀ A : GraphCode t, ∃ f : A.graph ↪g B.graph, PreservesValency A.graph B.graph f) :
    ∃ H : GraphCode t, ∃ lab : H.verts → Cardinal.{u}, LabelUniversal H.graph lab (ℵ_ α) t := by
  let χ := α.card + ℵ₀
  have hχ : ℵ₀ ≤ χ := le_add_self
  have ht : ℵ₀ ≤ t := hχ.trans ((Cardinal.cantor χ).le.trans h)
  exact label_universal_from_exact_valency hχ h hκ
    ((high_palette_at_aleph α ht).trans le_self_add) B hB

#print axioms high_palette_at_aleph
#print axioms label_universal_on_aleph_from_exact_valency

end
end IU.Root.TwoPosition.UncoloredLabels
