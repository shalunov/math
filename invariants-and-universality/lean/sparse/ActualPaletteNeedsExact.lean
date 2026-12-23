module
public import FinitePredecessorPaletteExact
public import BoundedBodyCatalogueExact
public import FiniteLadderCoordinatesExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTail MenuTheorem OpenReceiver.Bank IU.ValencyUpper CompleteBody
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (hP : PaletteBounded P m) (hm : ℵ₀ ≤ m)

variable (hK : ladder m = κ)

abbrev stepTail (n : ℕ) : BridgePacket.Tail κ (rank m n) :=
  ⟨DegreeCode.encode κ (rank m n) ((rank_lt_ladder m n).trans_eq hK),
     (DegreeCode.value_encode κ _ _).ge⟩

theorem stepTail_value (n : ℕ) : (stepTail hK n).val.value = rank m n :=
  DegreeCode.value_encode κ (rank m n) ((rank_lt_ladder m n).trans_eq hK)

def next (n : ℕ) (A : Packet P κ m (rank m (n+1))) :
    Menu (Packet P κ m (rank m n)) (rank m n) :=
  (stepTail_value hK n) ▸ sourceMenus A hm (mu_lt_rank m n) (Order.lt_succ _)
    ((rank_lt_ladder m (n+1)).trans_eq hK) (palette_packet_size hP A) (stepTail hK n)

abbrev BaseCode (κ m : Cardinal.{u}) := Diagram m.ord.ToType (InfLevel κ)

def baseCode (A : Packet P κ m (rank m 0)) : BaseCode κ m :=
  diagram (bodyNaming hm le_rfl (⟨A,palette_packet_size hP A⟩ :
    SmallBodies P κ m (rank m 0) m))

def needs : ∀ n, Packet P κ m (rank m n) → Set (BaseCode κ m)
  | 0,A => {baseCode hP hm A}
  | n+1,A => ⋃ a : (next hP hm hK n A).items, needs n a.val

theorem needs_size (n : ℕ) (A : Packet P κ m (rank m n)) :
    Cardinal.mk (needs hP hm hK n A) ≤ rank m n := by
  induction n with
  | zero =>
    rw [needs,Cardinal.mk_singleton]
    exact ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hm).trans (mu_lt_rank m 0).le
  | succ n ih =>
    rw [needs]
    refine ((Cardinal.mk_iUnion_le _).trans
      (mul_le_mul' (next hP hm hK n A).bound (ciSup_le' fun a => ih a.val))).trans ?_
    exact (Cardinal.mul_eq_self (hm.trans (mu_lt_rank m n).le)).trans_le (Order.le_succ _)

#print axioms needs_size
end
end IU.Root.BlockIncidence.WholeStar.Body
