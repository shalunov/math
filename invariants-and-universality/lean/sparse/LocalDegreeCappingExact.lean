module
public import CountedCompleteProfiles
public import InvariantsAndUniversality.Universality.RootValency.GraphCode
public import StrongReflection
public import EventualSCHExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.LocalDegreeCapping
open IU.ValencyUpper StrongReflection
noncomputable section

structure Assumptions (χ t : Cardinal.{u}) : Prop where
  infinite : ℵ₀ ≤ χ
  tall : χ < t
  power : t ^ χ = t
  palette : Cardinal.mk (DegreeCode (Order.succ t)) ≤ χ
  limitCof : ∀ s, ℵ₀ ≤ s → s ≤ t → Order.IsSuccLimit s → s.ord.cof ≤ χ

variable {χ t : Cardinal.{u}} (h : Assumptions χ t)

include h in
theorem localSmallCover (r : Cardinal.{u}) (hr : χ ≤ r) (X : Type u) (hX : Cardinal.mk X ≤ t) :
    HasSmallCover X r t := by
  by_cases hSmall : Cardinal.mk X ≤ r
  · exact hasSmallCover_full hSmall (Cardinal.one_le_aleph0.trans (h.infinite.trans h.tall.le))
  · have hC := small_covers_power χ r (Cardinal.mk X) h.infinite hr (le_of_not_ge hSmall)
      (fun s hrs hs hLim => h.limitCof s (h.infinite.trans (hr.trans hrs.le)) (hs.trans hX) hLim) X rfl
    exact hasSmallCover_mono ((Cardinal.power_le_power_right hX).trans_eq h.power) hC

theorem graph_valency_le {V : Type u} (G : SimpleGraph V) (x : V) :
    valency G x ≤ Cardinal.mk V := Cardinal.mk_subtype_le _

theorem encoded_card (G : GraphCode t) : Cardinal.mk G.verts ≤ t :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_out t)

abbrev Names (U : GraphCode t) := U.verts × DegreeCode (Order.succ t)

def frame (U : GraphCode t) : LabeledNameGraph (Names U) (Order.succ t) χ where
  graph := U.graph.comap Prod.fst
  entry _ := t
  label x := x.2.value
  theta_lt_entry _ := h.tall
  entry_lt_cap _ := Order.lt_succ t
  label_lt_cap x := x.2.value_lt
  theta_lt_cap := h.tall.trans (Order.lt_succ t)

include h in
theorem names_le (U : GraphCode t) : Cardinal.mk (Names U) ≤ t := by
  change Cardinal.mk (U.verts × DegreeCode (Order.succ t)) ≤ t
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' (encoded_card U) (h.palette.trans h.tall.le)).trans_eq
    (Cardinal.mul_eq_self (h.infinite.trans h.tall.le))

def banks (U : GraphCode t) : EntryBanks (frame h U) (fun _ => t) :=
  fun b => buildEntryCatalogue (frame h U) b.val t (h.infinite.trans h.tall.le)
    ((Cardinal.mk_subtype_le _).trans (names_le h U)) h.palette h.power (localSmallCover h)

def keep (U : GraphCode t) : Set (frame h U).RawCopies :=
  {p | Admitted (frame h U) (fun _ => t) (banks h U) p}

theorem keep_card (U : GraphCode t) : Cardinal.mk (keep h U) ≤ t := by
  let D := frame h U
  let B := banks h U
  let F (x : keep h U) : Σ z : Names U, AdmittedProfile D (fun _ => t) B z :=
    ⟨x.val.1,⟨x.val.2,x.property⟩⟩
  have hF : Function.Injective F := fun _ _ he =>
    Subtype.ext (congrArg (fun a : Σ z : Names U, AdmittedProfile D (fun _ => t) B z =>
      (⟨a.1,a.2.val⟩ : D.RawCopies)) he)
  refine (Cardinal.mk_le_of_injective hF).trans ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => t) (fun x => ?_)).trans ?_
  · exact mk_admittedProfile_le D (fun _ => t) B x (h.infinite.trans h.tall.le) h.palette h.power
  · rw [Cardinal.sum_const']
    exact (mul_le_mul' (names_le h U) le_rfl).trans_eq (Cardinal.mul_eq_self (h.infinite.trans h.tall.le))

theorem keep_prefix (U : GraphCode t) (r : Cardinal.{u}) :
    Cardinal.mk {p : keep h U // (frame h U).entry p.val.1 ≤ r} ≤ r := by
  by_cases htr : t ≤ r
  · exact (Cardinal.mk_subtype_le _).trans ((keep_card h U).trans htr)
  · have hE : IsEmpty {p : keep h U // (frame h U).entry p.val.1 ≤ r} :=
      ⟨fun p => htr p.property⟩
    let _ := hE
    rw [Cardinal.mk_eq_zero]
    exact zero_le

def localEmbed {U G : GraphCode t} (f : G.graph ↪g U.graph) : G.graph ↪g (frame h U).graph where
  toFun x := (f x, DegreeCode.encode (Order.succ t) (valency G.graph x)
    ((graph_valency_le G.graph x).trans_lt ((encoded_card G).trans_lt (Order.lt_succ t))))
  inj' := fun _ _ he => f.injective (congrArg Prod.fst he)
  map_rel_iff' := f.map_adj_iff

theorem localEmbed_degree {U G : GraphCode t} (f : G.graph ↪g U.graph) (x : G.verts) :
    (frame h U).label (localEmbed h f x) = valency G.graph x := by
  change (DegreeCode.encode (Order.succ t) (valency G.graph x)
    ((graph_valency_le G.graph x).trans_lt ((encoded_card G).trans_lt (Order.lt_succ t)))).value = _
  exact DegreeCode.value_encode _ _ _

theorem localEmbed_guard {U G : GraphCode t} (f : G.graph ↪g U.graph) :
    GuestEdgeGuard (frame h U) (localEmbed h f) :=
  fun _ hn => (lt_irrefl t hn).elim

def localProfiles {U G : GraphCode t} (f : G.graph ↪g U.graph) :
    (frame h U).GuestProfiles (keep h U) (localEmbed h f) :=
  certifiedGuestProfiles (frame h U) (localEmbed h f) (fun _ => t) (banks h U)
    h.infinite (localEmbed_degree h f) (localEmbed_guard h f) (keep h U)
    (fun x r hr hs => certifiedGuestRaw_inBank (frame h U) (localEmbed h f) (fun _ => t)
      (banks h U) h.infinite (localEmbed_degree h f) (localEmbed_guard h f) x r hr hs)

theorem localCappedSize (U : GraphCode t) : Cardinal.mk ((frame h U).CappedCopies (keep h U)) ≤ t := by
  let D := frame h U
  let inc (x : D.CappedCopies (keep h U)) : keep h U := ⟨x.val,x.property.1⟩
  exact (Cardinal.mk_le_of_injective (f := inc) (fun _ _ he => Subtype.ext (congrArg
    (fun z : keep h U => z.val) he))).trans (keep_card h U)

def localHost (U : GraphCode t) : GraphCode t :=
  GraphCode.ofGraph ((frame h U).cappedCopyGraph (keep h U))
    (localCappedSize h U)

/-- One adapted host per original ordinary host; labels are consumed by
actual ambient valencies, including degree t, not returned as annotations. -/
theorem localHost_receives {U G : GraphCode t} (f : G.graph ↪g U.graph) :
    ∃ g : G.graph ↪g (localHost h U).graph,
      PreservesValency G.graph (localHost h U).graph g := by
  let P := localProfiles h f
  let D := frame h U
  let e := GraphCode.normalIso (D.cappedCopyGraph (keep h U))
    (localCappedSize h U)
  let j := P.embed D
  have hj := P.embed_preserves_valency D (fun r _ _ => keep_prefix h U r) (localEmbed_degree h f)
  exact ⟨e.toEmbedding.comp j,fun x => (hj x).trans (valency_iso e (j x))⟩

def paletteEquiv (t : Cardinal.{u}) : DegreeCode (Order.succ t) ≃ {d : Cardinal.{u} // d ≤ t} :=
  Equiv.ofBijective (fun d => ⟨d.value,Order.le_of_lt_succ d.value_lt⟩)
    ⟨fun _ _ h => DegreeCode.value_injective (congrArg Subtype.val h), by
      rintro ⟨d,hd⟩
      refine ⟨DegreeCode.encode _ d (hd.trans_lt (Order.lt_succ t)),Subtype.ext ?_⟩
      exact DegreeCode.value_encode _ _ _⟩

theorem palette_iff (χ t : Cardinal.{u}) :
    Cardinal.mk (DegreeCode (Order.succ t)) ≤ χ ↔
      Cardinal.mk {d : Cardinal.{u} // d ≤ t} ≤ Cardinal.lift.{u+1} χ := by
  have he := Cardinal.mk_congr_lift (paletteEquiv t)
  rw [Cardinal.lift_id'.{u,u+1}] at he
  rw [← he,Cardinal.lift_le]

theorem palette_at_aleph {α : Ordinal.{u}} {t : Cardinal.{u}} (ht : t < ℵ_ α) :
    Cardinal.mk (DegreeCode (Order.succ t)) ≤ ℵ₀ + α.card := by
  let F (d : DegreeCode (Order.succ t)) : DegreeCode (ℵ_ α) :=
    DegreeCode.encode _ d.value ((Order.le_of_lt_succ d.value_lt).trans_lt ht)
  have hF : Function.Injective F := by
    intro a b h
    apply DegreeCode.value_injective
    have hh := congrArg (fun d : DegreeCode (ℵ_ α) => d.value) h
    simpa [F] using hh
  exact (Cardinal.mk_le_of_injective hF).trans (mk_degreeCode_aleph_le α)

theorem powerAssumptions (α : Ordinal.{u}) (ν : Cardinal.{u})
    (hν : α.card + ℵ₀ ≤ ν) (hNuLambda : (2 : Cardinal.{u}) ^ ν < ℵ_ α) :
    Assumptions (α.card + ℵ₀) (2 ^ ν) := by
  have hχ : ℵ₀ ≤ α.card + ℵ₀ := le_add_of_nonneg_left zero_le
  refine ⟨hχ,hν.trans_lt (Cardinal.cantor ν),?_,?_,?_⟩
  · rw [← Cardinal.power_mul,Cardinal.mul_eq_max (hχ.trans hν) hχ,max_eq_left hν]
  · exact (palette_at_aleph hNuLambda).trans_eq (add_comm _ _)
  · intro s hωs hs hLim
    rcases hωs.eq_or_lt with he|hlt
    · have hf : s.ord.cof = ℵ₀ := he ▸ Cardinal.isRegular_aleph0.cof_ord
      exact hf.trans_le hχ
    · exact EventualSCH.cofinality_at_limit hlt (hs.trans_lt hNuLambda) hLim

include h in
theorem budget_equivalence (q : Cardinal.{u}) :
    localNumber t ≤ q ↔ ordinaryHostNumber t ≤ q := by
  constructor
  · intro hh
    have hc := (orderCof_le_iff_cofinalAt (X := LocalCode t) q).mp hh
    apply (orderCof_le_iff_cofinalAt (X := GraphCode t) q).mpr
    exact cofinalAt_of_coding (fun G : GraphCode t => (⟨G⟩ : LocalCode t)) (fun H : LocalCode t => H.code)
      (fun _ _ hf => ⟨hf.choose⟩) q hc
  · intro hh
    have hc := (orderCof_le_iff_cofinalAt (X := GraphCode t) q).mp hh
    apply (orderCof_le_iff_cofinalAt (X := LocalCode t) q).mpr
    exact cofinalAt_of_coding (fun G : LocalCode t => G.code)
      (fun U : GraphCode t => (⟨localHost h U⟩ : LocalCode t))
      (fun _ _ hf => localHost_receives h hf.some) q hc

/-- The precise printed conclusion of Corollary 17.3.4:
one host per ordinary host, with equality of the two least cardinal
budgets, also when a guest vertex has degree exactly t. -/
theorem uni_val_local_capping {χ t : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) (ht : χ < t)
    (hPow : t ^ χ = t) (hLabels : Cardinal.mk {d : Cardinal.{u} // d ≤ t} ≤ Cardinal.lift.{u+1} χ)
    (hLimit : ∀ s, ℵ₀ ≤ s → s ≤ t → Order.IsSuccLimit s → s.ord.cof ≤ χ) :
    localNumber t = ordinaryHostNumber t := by
  let h : Assumptions χ t := ⟨hχ,ht,hPow,(palette_iff χ t).mpr hLabels,hLimit⟩
  exact ((budget_equivalence h _).mpr le_rfl).antisymm ((budget_equivalence h _).mp le_rfl)

/-- Its printed power-cardinal specialization, in fact without any
extra requirement on the ambient aleph index beyond the displayed
inequalities. -/
theorem uni_val_local_capping_power (α : Ordinal.{u}) (ν : Cardinal.{u})
    (hν : α.card + ℵ₀ ≤ ν) (hNuLambda : (2 : Cardinal.{u}) ^ ν < ℵ_ α) :
    localNumber (2 ^ ν) = ordinaryHostNumber (2 ^ ν) := by
  let h := powerAssumptions α ν hν hNuLambda
  exact uni_val_local_capping h.infinite h.tall h.power ((palette_iff _ _).mp h.palette) h.limitCof

#print axioms localHost_receives
#print axioms palette_iff
#print axioms budget_equivalence
#print axioms uni_val_local_capping
#print axioms uni_val_local_capping_power
end
end IU.Root.LocalDegreeCapping
