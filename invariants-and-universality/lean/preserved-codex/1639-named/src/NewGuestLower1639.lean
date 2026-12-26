import GraphObstruction1639
import SectionLaws1639
import OrdinaryRows1639

/-! Nonabelianness detected on any new guest, and the Cohen obstruction
for all named families, even when their groups have no imposed laws. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open IU1631 IU1638
namespace IU1639.NamedGroup
universe u v
variable {κ : Cardinal.{u}} {B : Type v} [CompleteBooleanAlgebra B]
    {t : Bool} {p s : B} {R : ℕ → B} {q : Cardinal.{u}}

theorem Family.restrict (h : Family t p κ R q) (hs : s ≤ p) : Family t s κ R q := by
  obtain ⟨J,H,hJ,hg,hi,hc⟩ := h
  exact ⟨J,H,hJ,fun i => hs.trans (hg i),fun ht i => hs.trans (hi ht i),
    fun A => (inf_le_inf_right _ hs).trans (hc A)⟩

def nonabelian (κ : Cardinal.{u}) (R : ℕ → B) : B :=
  ⨆ A : Table κ B, modelTest R A ⊓
    (⨆ i, ⨆ j, A.1 i ⊓ A.1 j ⊓ (central A i j)ᶜ)

theorem read_central {G : Type u} [Group G] (a : G ↪ Slot κ) (x y : G) :
    central (guestCode a) (a x) (a y) ↔ x*y = y*x := by
  simp only [central,iSup_Prop_eq,inf_Prop_eq]
  constructor
  · rintro ⟨z,hz,ht⟩
    exact a.injective (((graph_mul a x y z).mp hz).symm.trans ((graph_mul a y x z).mp ht))
  · intro h
    exact ⟨_,(graph_mul a x y _).mpr rfl,(graph_mul a y x _).mpr (congrArg a h)⟩

theorem read_nonabelian (hk : ℵ₀ ≤ κ) (V : ℕ → Prop) :
    nonabelian κ V ↔ ¬AbelianLaw.{u} (equations V) := by
  simp only [nonabelian,iSup_Prop_eq,inf_Prop_eq]
  constructor
  · rintro ⟨A,hA,i,j,⟨hi,hj⟩,hn⟩ h
    obtain ⟨G,_,a,rfl⟩ := realize A hA.1
    obtain ⟨x,rfl⟩ := hi
    obtain ⟨y,rfl⟩ := hj
    exact hn ((read_central a x y).mpr
      (commutatorElement_eq_one_iff_mul_comm.mp (h G ((code_model V a).mp hA) x y)))
  · intro h
    obtain ⟨A,hA,x,y,hn⟩ := (not_abelian_iff (equations V)).mp h
    let : Group A.verts := A.group
    have hs : #A.verts ≤ κ := (mk_subtype_le _).trans ((mk_ord_toType _).le.trans hk)
    let a := toOrdinalSlots hs
    exact ⟨guestCode a,(code_model V a).mpr ((boundedCode_iff _ A).mp hA),
      a x,a y,⟨⟨x,rfl⟩,⟨y,rfl⟩⟩,fun hc =>
        hn (commutatorElement_eq_one_iff_mul_comm.mpr ((read_central a x y).mp hc))⟩

theorem named_middle_lower (hk : ℵ₀ < κ) (h : HypothesisA κ)
    {p : AddRO (Order.succ κ)} {V : ℕ → AddRO (Order.succ κ)}
    (hn : ⊥ < p ⊓ nonabelian κ V) (hf : Family t p κ V q) : Order.succ κ ≤ q := by
  unfold nonabelian at hn
  obtain ⟨A,hA⟩ := positivePiece hn inf_le_right
  obtain ⟨i,hi⟩ := positivePiece hA (inf_le_right.trans inf_le_right)
  obtain ⟨j,hj⟩ := positivePiece hi inf_le_right
  generalize hs : _ ⊓ (A.1 i ⊓ A.1 j ⊓ (central A i j)ᶜ) = s at hj
  have hm : s ≤ modelTest V A := hs ▸
    (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_left)))
  let K : Fiber κ (AddRO (Order.succ κ)) := ⟨A,s,hm.trans inf_le_left,slot_nonempty hk.le⟩
  have ht : s ≤ A.1 i ⊓ A.1 j ⊓ (central A i j)ᶜ := hs ▸ inf_le_right
  obtain ⟨x,hx⟩ := K.label i (ht.trans (inf_le_left.trans inf_le_left))
  obtain ⟨y,hy⟩ := K.label j (ht.trans (inf_le_left.trans inf_le_right))
  have hp : s ≤ p := hs ▸ (inf_le_left.trans
    (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  refine lower_of_congruence hk h hj (K.models hm) x y ?_ (hf.restrict hp)
  apply bot_unique
  have hc := (K.commute (inf_le_left.trans hx) (inf_le_left.trans hy)).mpr
    (show s ⊓ K.congruence.eq (x*y) (y*x) ≤ K.congruence.eq (x*y) (y*x) from inf_le_right)
  exact (le_inf hc (inf_le_left.trans (ht.trans inf_le_right))).trans_eq inf_compl_eq_bot

end IU1639.NamedGroup
