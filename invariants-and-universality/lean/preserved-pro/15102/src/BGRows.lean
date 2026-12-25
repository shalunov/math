import BGUpper

/-! Countable blocks. A standard-Borel table of partial functions records all
relations and all donor values simultaneously. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

open BorelWordTests

abbrev Rows (T : Set Law) (n : ℕ) (D : Type) := Local T ℵ₀ (n+1) → Bool × D
abbrev Labels := BorelTableLabel

variable (T : Set Law) (n : ℕ) (D : Type) [CommGroup D]

def readRows (H : (Fin (n+1) → Labels) → Rows T n D) :
    (Fin (n+1) → Labels) → Palette T ℵ₀ (n+1) D :=
  fun v w => if (H v w).1 then some (H v w).2 else none

def writeRows (H : (Fin (n+1) → Slot.{0} continuum) → Palette T ℵ₀ (n+1) D) :
    (Fin (n+1) → Slot.{0} continuum) → Rows T n D :=
  fun v w => ((H v w).isSome,(H v w).getD 1)

variable [MeasurableSpace D] [StandardBorelSpace D]

theorem kunen_rows (hk : Kunen ℝ) :
    ∃ H : (Fin (n+1) → Labels) → Rows T n D, Measurable H ∧
      ∀ f : (Fin (n+1) → Slot.{0} continuum) → Palette T ℵ₀ (n+1) D,
        ∃ e : Slot.{0} continuum ↪ Labels, ∀ v, readRows T n D H (e ∘ v) = f v := by
  have : Countable (Local T ℵ₀ (n+1)) := countable_local T _
  let rb := standardBorelReadBack (Rows T n D)
  obtain ⟨R,hR,hDec⟩ := kunen_single_decoder ℝ hk
  have hE : #Cantor ≤ #ℝ := cantor_cardinal.trans_le Cardinal.mk_real.ge
  have hDec' := decoder_restrict hDec ((Cardinal.le_def _ _).mp hE).some
  let k (xs : Fin (n+1) → Labels) (i : Fin (n+1)) := labelDecoder n i.val (xs i)
  let H := rb.decode ∘ finiteCantorTensor R n ∘ k
  have hk' : Measurable k := Measurable.of_eval fun i =>
    (labelDecoder_measurable n i.val).comp (measurable_pi_apply i)
  refine ⟨H,rb.decode_measurable.comp ((finiteCantorTensor_measurable R hR n).comp hk'),?_⟩
  intro f
  have hc : #(Slot.{0} continuum) ≤ continuum := (Cardinal.mk_ord_toType _).le
  let tag : Slot.{0} continuum ↪ Cantor := ((Cardinal.le_def _ _).mp (hc.trans_eq cantor_cardinal.symm)).some
  obtain ⟨l,hl⟩ := finiteCantorTensor_factors hDec' hc n (rb.encode ∘ writeRows T n D f)
  let keys (x : Slot.{0} continuum) := cantorJoin (fun z =>
    if h : (Nat.unpair z).2 < n+1 then l ⟨_,h⟩ x else fun _ => false)
  let e : Slot.{0} continuum ↪ Labels :=
    ⟨fun x => toLex (toLex (tag x),toLex (keys x)),
      fun _ _ he => tag.injective (congrArg (fun j : Labels => ofLex (labelEq j).1) he)⟩
  refine ⟨e,fun v => ?_⟩
  have ek : k (e ∘ v) = fun i => l i (v i) := by
    funext i
    change cantorRow (keys (v i)) (Nat.pair n i.val) = _
    simp only [keys,cantorRow_join,Nat.unpair_pair,dite_eq_left i.isLt]
  have er : H (e ∘ v) = writeRows T n D f v := by
    change rb.decode (finiteCantorTensor R n (k (e ∘ v))) = _
    rw [ek,hl]
    exact rb.reads _
  funext w
  unfold readRows
  rw [er]
  cases he : f v w <;> simp [writeRows,he]

abbrev RowsHost (H : (Fin (n+1) → Labels) → Rows T n (BorelAbelianDonor T)) :=
  Host (readers T ℵ₀ (readRows T n (BorelAbelianDonor T) H))

def UniversalGroup (G : Type) [Group G] : Prop :=
  Class T n ℵ₀ G ∧ ∀ (A : Type) [Group A], #A ≤ continuum → Class T n ℵ₀ A →
    ∃ f : A →* G, Function.Injective f

theorem kunen_group_rows (hk : Kunen ℝ)
    (hBound : ∀ (G : Type) [Group G], Models T G → centralLayer G (n+1) = ⊥) :
    ∃ H : (Fin (n+1) → Labels) → Rows T n (BorelAbelianDonor T), Measurable H ∧
      UniversalGroup T n (RowsHost T n H) := by
  let _ : StandardBorelSpace (BorelAbelianDonor T) := borelAbelianDonor_standardBorel T
  obtain ⟨H,hH,recv⟩ := kunen_rows T n (BorelAbelianDonor T) hk
  let R := readRows T n (BorelAbelianDonor T) H
  have hc : centralLayer (F T ℵ₀ Labels) (n+1) = ⊥ := hBound _ (relativelyFree_models T _)
  refine ⟨H,hH,host_class _ (readers_coherent T ℵ₀ R) hc (abelianLawPart_models T BorelAbelianBase),?_⟩
  intro G _ hsize hG
  obtain ⟨hT,C,hC,hL,hgen⟩ := hG
  let _ : C.Normal := Subgroup.normal_of_le_center hC
  obtain ⟨g,hg,hdel⟩ := pad_mark C le_rfl aleph0_le_continuum hsize hgen
  let _ : CommGroup C := { C.toGroup with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hC y.property) x.val) }
  have hsizeC : #C ≤ continuum := (Cardinal.mk_le_of_injective Subtype.val_injective).trans hsize
  obtain ⟨η,hη⟩ := borelAbelianDonor_receives T hsizeC
    (Models_of_injective T hT C.subtype Subtype.val_injective)
  obtain ⟨e,he⟩ := recv (guestTable hT η g)
  exact embed_from_table hT C hC hL η hη g hg hdel R e he hc

#print axioms kunen_rows
#print axioms kunen_group_rows
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

