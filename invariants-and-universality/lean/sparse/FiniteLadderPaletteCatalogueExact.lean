module
public import ActualPaletteNeedsExact
public import LadderProductConversionExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTail MenuTheorem OpenReceiver.Bank IU.ValencyUpper CompleteBody
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (hP : PaletteBounded P m) (hm : ℵ₀ ≤ m)
variable (hK : ladder m = κ)

theorem next_from_any (n : ℕ) (A : Packet P κ m (rank m (n+1)))
    (d : Below (κ:=κ) (k:=rank m n) (b:=rank m (n+1))) :
    (below_succ_eq d) ▸ sourceMenus A hm (mu_lt_rank m n) (Order.lt_succ _)
      ((rank_lt_ladder m (n+1)).trans_eq hK) (palette_packet_size hP A) d.val =
        next hP hm hK n A := by
  have he : d.val = stepTail hK n :=
    Subtype.ext (DegreeCode.value_injective ((below_succ_eq d).trans (stepTail_value hK n).symm))
  let R (t : BridgePacket.Tail κ (rank m n)) :=
    sourceMenus A hm (mu_lt_rank m n) (Order.lt_succ _) ((rank_lt_ladder m (n+1)).trans_eq hK)
      (palette_packet_size hP A) t
  have aux {t t' : BridgePacket.Tail κ (rank m n)} (h : t = t')
      (z : t.val.value = rank m n) (z' : t'.val.value = rank m n) :
      (z ▸ R t : Menu _ _) = (z' ▸ R t' : Menu _ _) := by
    subst t'
    rfl
  exact aux he (below_succ_eq d) (stepTail_value hK n)

theorem base_code_dominates {A B : Packet P κ m (rank m 0)}
    (h : baseCode hP hm A = baseCode hP hm B) : A ≤ B :=
  ⟨equal_diagram_emb
    (bodyNaming hm le_rfl (⟨A,palette_packet_size hP A⟩ : SmallBodies P κ m (rank m 0) m))
    (bodyNaming hm le_rfl (⟨B,palette_packet_size hP B⟩ : SmallBodies P κ m (rank m 0) m))
    h (hm.trans (mu_lt_rank m 0).le)⟩

theorem catalogue_from_needs (N : ℕ) (T : SmallSubset (BaseCode κ m) (rank m N)) :
    ∀ n ≤ N, ∃ F : Set (Packet P κ m (rank m n)), Cardinal.mk F ≤ rank m N ∧
      ∀ A, needs hP hm hK n A ⊆ T.val → ∃ B ∈ F, A ≤ B := by
  intro n
  induction n with
  | zero =>
    intro _
    let R := {t : T.val // ∃ A : Packet P κ m (rank m 0), baseCode hP hm A = t.val}
    let f (r : R) : Packet P κ m (rank m 0) := r.property.choose
    refine ⟨Set.range f,Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le _).trans T.property),?_⟩
    intro A hA
    let t : T.val := ⟨baseCode hP hm A,hA (Set.mem_singleton _)⟩
    let r : R := ⟨t,⟨A,rfl⟩⟩
    exact ⟨f r,⟨r,rfl⟩,base_code_dominates hP hm r.property.choose_spec.symm⟩
  | succ n ih =>
    intro hn
    obtain ⟨F,hF,hFcov⟩ := ih (n.le_succ.trans hn)
    let e : F ↪ (rank m N).ord.ToType := Classical.choice
      ((Cardinal.le_def _ _).mp (hF.trans_eq (Cardinal.mk_ord_toType _).symm))
    have hCov : HasSmallCover F (rank m n) (rank m N) :=
      hasSmallCover_of_embedding e (by
        rw [rank_eq m N]
        exact small_covers_finite_successor m hm (N+1) (rank m n)
          (mu_lt_rank m n).le _ (Cardinal.mk_ord_toType _))
    refine from_predecessor_palette hP hm (mu_lt_rank m n)
      ((rank_lt_ladder m (n+1)).trans_eq hK) (rank_mono m (n.le_succ.trans hn))
      (fun A => needs hP hm hK (n+1) A ⊆ T.val) (fun A => needs hP hm hK n A ⊆ T.val)
      F hFcov hCov ?_
    intro A hA d a ha
    have ht : ((below_succ_eq d) ▸ a : Packet P κ m (rank m n)) ∈ (next hP hm hK n A).items := by
      have same {q : Cardinal.{u}} (he : q = rank m n) (R : Menu (Packet P κ m q) q)
          (x : Packet P κ m q) (hx : x ∈ R.items) : he ▸ x ∈ (he ▸ R : Menu _ _).items := by
        cases he
        exact hx
      exact (next_from_any hP hm hK n A d) ▸ same _ _ a ha
    intro x hx
    exact hA (Set.mem_iUnion.mpr ⟨⟨_,ht⟩,hx⟩)

theorem menu_needs_size (n : ℕ) (M : Menu (Packet P κ m (rank m n)) (rank m n)) :
    Cardinal.mk (⋃ a : M.items, needs hP hm hK n a.val) ≤ rank m n :=
  ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' M.bound
    (ciSup_le' fun a => needs_size hP hm hK n a.val))).trans_eq
      (Cardinal.mul_eq_self (hm.trans (mu_lt_rank m n).le))

def rank_conversion (n : ℕ) : ScaleConversion (BaseCode κ m) P κ m (rank m n) where
  request M := ⟨⋃ a : M.items, needs hP hm hK n a.val,menu_needs_size hP hm hK n M⟩
  receive T :=
    let h := catalogue_from_needs hP hm hK n T n le_rfl
    ⟨h.choose,h.choose_spec.1⟩
  covers := by
    intro M T h A hA
    exact (catalogue_from_needs hP hm hK n T n le_rfl).choose_spec.2 A
      (fun x hx => h (Set.mem_iUnion.mpr ⟨⟨A,hA⟩,hx⟩))

def high_palette_converter {b : Cardinal.{u}} (hmb : m < b) (hbκ : b < κ) :
    ScaleConversion (BaseCode κ m) P κ m b :=
  let e := rank_complete hmb (hbκ.trans_eq hK.symm)
  e.choose_spec.symm ▸ rank_conversion hP hm hK e.choose

#print axioms rank_conversion
#print axioms high_palette_converter
end
end IU.Root.BlockIncidence.WholeStar.Body
