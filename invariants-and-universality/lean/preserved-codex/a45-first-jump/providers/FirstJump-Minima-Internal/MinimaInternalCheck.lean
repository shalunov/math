import FirstJump.Minima.Internal

open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Cubical FirstJump.Minima.Internal
namespace FirstJump.Minima.InternalCheck
universe u
variable {M : Model.{u}}

/-- Producer, using explicit native enumerators and arbitrary denominators. -/
theorem producer (y : Real M) :
    ∃ m, MartinLof y m ∧
      (∃ U h, Computes (bit y) h ∧ Enumerates h U ∧ ¬OpenAt U 0 m ∧
        ∀ z, ¬OpenAt U 0 z → ∀ i, Agree m z i → bit m i = 1 → bit z i = 1) ∧
      (∃ a b : Fn M, Computes (bit y) a ∧ Computes (bit y) b ∧ a 0 = 0 ∧
        (∀ i, 0 < b i) ∧
        (∀ s t, s ≤ t → Rounding.times (b t) (a s) ≤ Rounding.times (b s) (a t)) ∧
        ∀ i k, (∃ s, Rounding.times (b s) k < stretch (a s) i) ↔
          (∃ t, stretch k t < stretch (rank m t) i)) ∧
      TLe m (jump y) ∧ TLe (jump y) (join y m) ∧ degree (join y m) = degree (jump y) := by
  obtain ⟨m,h⟩ := exists_randomMinimum y
  obtain ⟨U,d,_,p,q⟩ := h.present
  obtain ⟨f,t,e⟩ := uniform_of_le d
  exact ⟨m,h.1,⟨U,f,t,e,p,q⟩,h.leftCE.name,h.le_jump,h.jump_le,h.jump⟩

theorem both_orders (y r s : Real M) :
    (MartinLof y (join r s) ↔ MartinLof y r ∧ MartinLof (join y r) s) ∧
    (MartinLof y (join r s) ↔ MartinLof y s ∧ MartinLof (join y s) r) :=
  ⟨vanLambalgen,vanLambalgen_rev⟩

/-- Independent formulation of every quantifier of the forward chain. -/
def often (P : Real M → Prop) := ∀ b, ∃ x, TLe b x ∧ P x

def first (F : Real M → M.obj) :=
  ∃ b, ∀ y, TLe b y → ∃ v, F y = degree v ∧ TLe (jump y) v

def second (F : Real M → M.obj) :=
  often (fun y => ∃ v, F y = degree v ∧ ∃ r, MartinLof y r ∧ TLe r (jump y) ∧ TLe r v)

def third (F : Real M → M.obj) :=
  often (fun y => ∃ v, F y = degree v ∧ ∃ d, TLe d (jump y) ∧ TLe d v ∧
    ¬ ∃ z, MartinLof (join y d) z ∧ TLe d (join y z))

def fourth (F : Real M → M.obj) :=
  often (fun y => ∃ v, F y = degree v ∧ ∃ m, MartinLof y m ∧
    (∃ a b : Fn M, Computes (bit y) a ∧ Computes (bit y) b ∧
      (∀ i, 0 < b i) ∧
      (∀ s t, s ≤ t → Rounding.times (b t) (a s) ≤ Rounding.times (b s) (a t)) ∧
      ∀ i k, (∃ s, Rounding.times (b s) k < stretch (a s) i) ↔
        (∃ t, stretch k t < stretch (rank m t) i)) ∧
    ∃ V W, (∃ p, Computes (bit v) p ∧ Enumerates p V) ∧
      (∃ q, Computes (bit (jump y)) q ∧ Enumerates q W) ∧
      (∀ j n, stretch (charge W j n) (S j) ≤ pow n) ∧
      ∀ j, OpenAt V j m ∧ ∀ k, ∃ E, Bound E k ∧
        ∀ r, OpenAt V j r ∧ ¬OpenAt W j r → OpenAt E k r)

theorem forward :
    ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
      DegreeMap F → (∃ b, ∀ y, TLe b y → ∃ v, F y = degree v ∧ TLe y v) →
      (first F → second F) ∧ (second F → third F) ∧ (third F → fourth F) :=
  ad_forward

#print axioms producer
#print axioms both_orders
#print axioms forward
#print axioms FirstJump.Minima.Internal.RandomMinimum.jump
#print axioms FirstJump.Minima.Internal.universal
#print axioms FirstJump.Minima.Internal.ae_random
#print axioms FirstJump.Minima.Internal.NonBase.same_enumeration

end FirstJump.Minima.InternalCheck
