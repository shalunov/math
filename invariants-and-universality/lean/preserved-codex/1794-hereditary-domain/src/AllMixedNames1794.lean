import CodedCompletion1794

/-! Replace an arbitrary Boolean coefficient by the conditions below it. The resulting
principal tree always has the same actual value. Density proves Boolean equality. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

def DenseImages (e : Presentation P B) : Prop := ∀ b, ⊥ < b → ∃ p, e.image p ≤ b

theorem densePositive : DenseImages (positive B) := fun b h => ⟨⟨b,h⟩,le_rfl⟩

open EastonGround in
theorem denseRegular : DenseImages (regular P) := by
  intro b hb
  have h : (roSet b).Nonempty := by
    by_contra hn
    exact hb.not_ge fun x hx => (hn ⟨x,hx⟩).elim
  obtain ⟨p,hp⟩ := h
  exact ⟨p,(condition_le_iff _ _).mpr hp⟩

theorem DenseImages.below (d : DenseImages e) {b v : B}
    (h : ∀ p, e.image p ≤ b → e.image p ≤ v) : b ≤ v := by
  by_contra hn
  have hp : ⊥ < b ⊓ vᶜ := lt_of_le_not_ge bot_le fun he =>
    hn (by simpa only [compl_compl] using
      le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr he))
  obtain ⟨p,le⟩ := d _ hp
  have hh := le_inf (h p (le.trans inf_le_left)) (le.trans inf_le_right)
  rw [inf_compl_eq_bot] at hh
  exact (e.pos p).not_ge hh

variable (e)
def splitWeights : Name B → Name B
  | .sup I f w => .sup {s : I × P // e.image s.2 ≤ w s.1}
      (fun s => splitWeights (f s.val.1)) (fun s => e.image s.val.2)

theorem principal_split (n : Name B) : Principal e (splitWeights e n) := by
  induction n with
  | sup I f w ih =>
    rw [splitWeights,Principal]
    exact fun s => ⟨⟨_,rfl⟩,ih _⟩

theorem interpret_split (k : P → Obj.{u}) (g : Obj.{u}) (n : Name B) :
    (interpret e k g (splitWeights e n)).Equiv (interpret e k g n) := by
  induction n with
  | sup I f w ih =>
    apply PSet.Mem.ext
    intro z
    rw [splitWeights,interpret_mem,interpret_mem]
    constructor
    · rintro ⟨s,⟨p,hp,le⟩,ez⟩
      exact ⟨s.val.1,⟨p,hp,le.trans s.property⟩,ez.trans (ih _)⟩
    · rintro ⟨i,⟨p,hp,le⟩,ez⟩
      exact ⟨⟨(i,p),le⟩,⟨p,hp,le_rfl⟩,ez.trans (ih i).symm⟩

variable {e}
theorem split_eq (d : DenseImages e) (n : Name B) : beq (splitWeights e n) n = ⊤ := by
  induction n with
  | sup I f w ih =>
    rw [splitWeights,beq_iff]
    apply top_unique
    refine le_inf (le_iInf fun s => le_himp_iff.mpr ?_)
      (le_iInf fun i => le_himp_iff.mpr ?_)
    · exact le_iSup_of_le s.val.1 (le_inf (inf_le_right.trans s.property)
        (le_top.trans (ih _).ge))
    · apply d.below
      intro p hp
      exact le_iSup_of_le ⟨(i,p),hp.trans inf_le_right⟩
        (le_inf le_rfl (le_top.trans ((beq_symm _ _).trans (ih i)).ge))

end IU1794.Extension.Internal.Ordinary.Total
end
