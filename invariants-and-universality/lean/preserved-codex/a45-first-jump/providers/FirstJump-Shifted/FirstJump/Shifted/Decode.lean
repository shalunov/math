import FirstJump.Shifted.Names

/-! The inverse on the closed space of valid names. -/

open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open RR.Cube (Point)
open InvariantsUniversality.Chapter8.MissingMass (split split_join join_split split_continuous)

def decode (c : Tape) : Point :=
  if h : ∃ p, Names p c then h.choose else fun _ => ⟨0,by norm_num⟩

theorem decode_correct {c : Tape} {p : Point} (h : Names p c) : decode c = p := by
  have g : ∃ p, Names p c := ⟨_,h⟩
  rw [decode,dite_eq_left g]
  exact names_injective g.choose_spec h

theorem decode_borel : Measurable decode := by
  let W := {z : Tape × Point | Names z.2 z.1}
  have mc : IsClosed W := names_closed continuous_snd continuous_fst
  have i : Set.InjOn Prod.fst W := by
    rintro ⟨x,y⟩ h ⟨u,v⟩ g e
    change x = u at e
    subst u
    exact Prod.ext rfl (names_injective h g)
  let zero : Point := fun _ => ⟨0,by norm_num⟩
  intro A ha
  have e : decode ⁻¹' A = Prod.fst '' (W ∩ Prod.snd ⁻¹' A) ∪
      ((Prod.fst '' W)ᶜ ∩ {x : Tape | zero ∈ A}) := by
    ext c
    have out (h : c ∉ Prod.fst '' W) : decode c = zero := by
      have w : ¬ ∃ p, Names p c := fun ⟨p,g⟩ => h ⟨(c,p),g,rfl⟩
      rw [decode,dite_eq_right w]
    constructor
    · intro a
      change decode c ∈ A at a
      by_cases h : c ∈ Prod.fst '' W
      · obtain ⟨⟨c,p⟩,hp,rfl⟩ := h
        exact .inl ⟨(c,p),⟨hp,by rw [decode_correct hp] at a; exact a⟩,rfl⟩
      exact .inr ⟨h,by rw [out h] at a; exact a⟩
    rintro (⟨⟨c,p⟩,⟨h,a⟩,rfl⟩|⟨h,a⟩)
    · change decode c ∈ A
      rw [decode_correct h]
      exact a
    change decode c ∈ A
    rw [out h]
    exact a
  rw [e]
  exact ((mc.measurableSet.inter (ha.preimage measurable_snd)).image_of_measurable_injOn
    measurable_fst (i.mono inter_subset_left)).union
    ((mc.measurableSet.image_of_measurable_injOn measurable_fst i).compl.inter
      (MeasurableSet.const _))

theorem continuous_decode {c : Tape → Tape} (h : Continuous c)
    (v : ∀ x, Names (decode (c x)) (c x)) : Continuous (fun x => decode (c x)) := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  let W := {z : Tape × Point | Names z.2 (c z.1) ∧ z.2 ∈ S}
  have m : IsClosed W := (names_closed continuous_snd (h.comp continuous_fst)).inter
    (hs.preimage continuous_snd)
  have e : (fun x => decode (c x)) ⁻¹' S = Prod.fst '' W := by
    ext x
    constructor
    · exact fun a => ⟨(x,_),⟨v x,a⟩,rfl⟩
    rintro ⟨⟨x,p⟩,⟨a,b⟩,rfl⟩
    change decode (c x) ∈ S
    rw [decode_correct a]
    exact b
  rw [e]
  exact (m.isCompact.image continuous_fst).isClosed

def base (y : Tape) := (split y).1
def desc (y : Tape) := (split y).2
def parameter (y : Tape) := decode (desc y)
def shift (y : Tape) := (split (desc y)).1

@[simp] theorem base_Y (b p t) : base (Y b p t) = b := by
  rw [Y,base,split_join]

@[simp] theorem desc_Y (b p t) : desc (Y b p t) = nameTape p t := by
  rw [Y,desc,split_join]

@[simp] theorem parameter_Y (b p t) : parameter (Y b p t) = p := by
  rw [parameter,desc_Y,decode_correct (nameTape_correct _ _)]

@[simp] theorem shift_Y (b p t) : shift (Y b p t) = t := by
  rw [shift,desc_Y,nameTape,split_join]

theorem rebuild {y : Tape} (hc : Names (parameter y) (desc y))
    (ht : Regular (parameter y) (shift y)) : Y (base y) (parameter y) (shift y) = y := by
  have e : desc y = nameTape (parameter y) (shift y) := hc.unique_at_regular ht
  rw [Y,← e]
  exact join_split _

end
end FirstJump.Shifted
