import IUEndUnequalAxesOmegaBound

open Set Function Cardinal Ordinal Order
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
noncomputable section
universe u

/-- One receiving table on the actual product, with independently chosen
row and column label maps for each guest table. -/
def EndTableUniversal (κ θ : Cardinal.{u}) : Prop :=
  ∃ d : Label κ × Label κ→Label κ,
    ∀ a : ℕ→Label θ→Label κ,∃ row : ℕ→Label κ,∃ col : Label θ→Label κ,
      ∀ n t,d (row n,col t)=a n t

private abbrev EndTableAxis := ULift.{u} Bool

private abbrev endTableTypes (θ : Cardinal.{u}) : EndTableAxis.{u}→Type u
  | ⟨false⟩ => ULift.{u} ℕ
  | ⟨true⟩ => Label θ

private def endTableTuple {θ : Cardinal.{u}} (n : ℕ) (t : Label θ) : Tuple (endTableTypes θ)
  | ⟨false⟩ => ULift.up n
  | ⟨true⟩ => t

private def endTableHostTuple {κ : Cardinal.{u}} (p : Label κ×Label κ) :
    EndTableAxis.{u}→Label κ
  | ⟨false⟩ => p.1
  | ⟨true⟩ => p.2

private theorem endTableTuple_eta {θ : Cardinal.{u}} (x : Tuple (endTableTypes θ)) :
    endTableTuple (x (ULift.up false)).down (x (ULift.up true))=x := by
  funext i
  rcases i with ⟨_|_⟩ <;> rfl

private theorem endTable_literal_decoder_iff (κ θ : Cardinal.{u}) :
    EndTableUniversal κ θ ↔
      ∃ F : (EndTableAxis.{u}→Label κ)→Label κ,∀ a,Reads (projections (endTableTypes θ)) F a := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨fun p=>d (p (ULift.up false),p (ULift.up true)),fun a=>?_⟩
    obtain ⟨row,col,h⟩ := hd (fun n t=>a (endTableTuple n t))
    let ll : (i : EndTableAxis.{u})→endTableTypes θ i→Label κ
      | ⟨false⟩ => fun n=>row n.down
      | ⟨true⟩ => col
    refine ⟨ll,fun x=>?_⟩
    change d (row (x (ULift.up false)).down,col (x (ULift.up true)))=a x
    rw [h,endTableTuple_eta]
  · rintro ⟨F,hF⟩
    refine ⟨fun p=>F (endTableHostTuple p),fun a=>?_⟩
    obtain ⟨labels,hh⟩ :=
      hF (fun x=>a (x (ULift.up false)).down (x (ULift.up true)))
    refine ⟨fun n=>labels (ULift.up false) (ULift.up n),
      labels (ULift.up true),fun n t=>?_⟩
    have eq : endTableHostTuple (labels (ULift.up false) (ULift.up n),labels (ULift.up true) t)=
        (fun i=>labels i (projections (endTableTypes θ) i (endTableTuple n t))) := by
      funext i
      rcases i with ⟨_|_⟩ <;> rfl
    change F (endTableHostTuple (labels (ULift.up false) (ULift.up n),labels (ULift.up true) t)) = a n t
    rw [eq]
    exact hh (endTableTuple n t)

theorem printed_endTable_decoder_iff_small
    {κ θ : Cardinal.{u}} (hs : κ.IsSingular) (sl : κ.IsStrongLimit)
    (hc : κ.ord.cof=ℵ₀) (hinf : ℵ₀≤θ) (hle : θ≤κ) :
    EndTableUniversal κ θ ↔ θ<Cardinal.lift.{u} printedBoundingNumber := by
  let i₀ : EndTableAxis.{u} := ULift.up false
  let i₁ : EndTableAxis.{u} := ULift.up true
  let X := endTableTypes θ
  have row : Cardinal.mk (X i₀)=ℵ₀ := by
    change Cardinal.mk (ULift.{u} ℕ)=ℵ₀
    rw [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
  have col : Cardinal.mk (X i₁)=θ := label_card _
  have hInf (i : EndTableAxis.{u}) : ℵ₀≤Cardinal.mk (X i) := by
    rcases i with ⟨_|_⟩
    · exact row.symm.le
    · exact hinf.trans_eq col.symm
  have hLast (i : EndTableAxis.{u}) : Cardinal.mk (X i)≤Cardinal.mk (X i₁) := by
    rcases i with ⟨_|_⟩
    · exact row.trans_le (hinf.trans_eq col.symm)
    · exact le_rfl
  have hRows (i : Other i₁) : Cardinal.mk (X i.val)≤Cardinal.mk (X i₀) := by
    rcases i with ⟨⟨_|_⟩,h⟩
    · exact le_rfl
    · exact (h rfl).elim
  have ne : i₀≠i₁ := by decide
  have bound := unequal_axes_marked hs sl i₁ i₀ ne hInf hLast hRows (col.trans_le hle)
  rw [row,col] at bound
  have fav : FavorableAxes κ.ord.cof ℵ₀ θ ↔ θ<Cardinal.lift.{u} printedBoundingNumber := by
    rw [hc,FavorableAxes,printed_omega_bounding_number_agrees]
    simp
  rw [endTable_literal_decoder_iff]
  constructor
  · rintro ⟨F,hF⟩
    by_contra h
    have neg : ¬FavorableAxes κ.ord.cof ℵ₀ θ := fun k=>h (fav.1 k)
    have low := bound.2 PUnit (fun _=>F) (fun a=>⟨PUnit.unit,hF a⟩)
    rw [Cardinal.mk_punit,axisCoverNumber,ite_eq_right neg] at low
    have bad : (1:Cardinal.{u}) < 2^κ := (Cardinal.one_lt_aleph0.trans_le hs.aleph0_le).trans
      (Cardinal.cantor κ)
    exact bad.not_ge low
  · intro h
    have pos := fav.2 h
    obtain ⟨W,F,e,c⟩ := bound.1
    rw [axisCoverNumber,ite_eq_left pos] at e
    obtain ⟨p⟩ := Cardinal.eq.1 (e.trans (show Cardinal.mk (PUnit : Type u)=1 from Cardinal.mk_punit).symm)
    refine ⟨F (p.symm PUnit.unit),fun a=>?_⟩
    obtain ⟨w,hw⟩ := c a
    have hw' : w=p.symm PUnit.unit := p.injective (Subsingleton.elim _ _)
    exact hw' ▸ hw

#print axioms printed_endTable_decoder_iff_small
end
end InvariantsUniversality.Chapter18
