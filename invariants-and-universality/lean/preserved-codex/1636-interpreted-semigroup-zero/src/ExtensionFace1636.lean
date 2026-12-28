import ExtensionInitial1636

/-! Projection for the Fσ ending, in a single interpreted extension.
All bijections and decoder graphs are sets in the quotient. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonGround IU1632 Steps

def Arithmetic {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) : Prop :=
  (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → Initial (card U κ)) ∧
  Equip (card U lam) (reals U) ∧
  Equip (card U theta) (power (card U nu)) ∧
  Equip (card U theta) (power (card U lam))

theorem projection {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))} (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) : Arithmetic U ∧ FSigmaSquare U := by
  obtain ⟨r,hr,_⟩ := h.rows.factor
  exact ⟨⟨fun _ hk => initial U (h.preserves.1 _ hk),real_equip U hr.bijective,
    power_equip U h.model.powerNu,power_equip U h.model.powerLam⟩,fsigma U h.model⟩

theorem successive_face (gch : GroundGCH) :
    ∃ (g : IU1635.Gates theta nu) (L : Hosts.Ladder) (F : Table g.Full)
      (e : Roster) (W : Name (PosetRO (Pair F e))) (U : Ultra (PosetRO (Pair F e))),
      Mixed.Calculation L F e W ∧ Integral.Short (PosetRO (Pair F e)) ∧ Integral.Realized W ∧
        Arithmetic U ∧ FSigmaSquare U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,g,L,_,_,_,_,_,_,F,e,W,h,hs,hr⟩ := Integral.successive_integral gch
  let _ := h.nontrivial
  obtain ⟨U,_⟩ := Ultra.through (bot_lt_top : (⊥ : PosetRO (Pair F e)) < ⊤)
  exact ⟨g,L,F,e,W,U,h,hs,hr,projection h U⟩
end IU.Model1636.Extension
