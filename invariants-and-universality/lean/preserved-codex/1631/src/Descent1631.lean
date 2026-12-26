import Ascent1631
import Width1631

/-! §16.3.1, lines 3164–3177. Each named list entry gives one fixed
ground system. The witnessing condition is part of each label, never part
of the list index. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1631
open Cardinal EastonBV EastonBV.Name IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

abbrev Below (p : B) := {q : B // ⊥ < q ∧ q ≤ p}
abbrev Code (p : B) (κ : Cardinal.{u}) := (Below p × Index B (Color κ)) ↪ Color κ

def compress (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ) (p : B) : Code p κ :=
  ((Cardinal.le_def _ _).mp (by
    rw [mk_prod, lift_id, lift_id, h, mk_ord_toType]
    exact (mul_le_mul' ((mk_subtype_le _).trans (size_le hκ h)) le_rfl).trans_eq
      (mul_eq_self hκ))).some

variable {p : B} (e : Code p κ) (D : Name B)

/-- Every slot must decode with the same positive q. At q the output
must equal a checked colour on the entire tuple of partition names. -/
def hit (t : I → Color κ) (c : Color κ) : Prop :=
  ∃ (q : Below p) (s : I → Index B (Color κ)),
    (∀ i, t i = e (q, s i)) ∧ q.val ≤ atTuple D (fun i => denote (s i)) (checked B c)

theorem hit_unique (hi : Nonempty I) (hD : p ≤ decoderTruth I κ D)
    {t : I → Color κ} {a b : Color κ} (ha : hit e D t a) (hb : hit e D t b) : a = b := by
  obtain ⟨q,s,hs,ha⟩ := ha
  obtain ⟨r,u,hu,hb⟩ := hb
  have h (i : I) := e.injective ((hs i).symm.trans (hu i))
  have hqr : q = r := congrArg Prod.fst (h hi.some)
  have hsu : s = u := funext fun i => congrArg Prod.snd (h i)
  subst r u
  have ht : q.val ≤ tupleType κ (fun i => denote (s i)) :=
    le_iInf fun i => le_top.trans (denote_mem _).ge
  have hd := decoder_unique (q.property.2.trans hD) ht ha hb
  by_contra ne
  exact q.property.1.not_ge (hd.trans_eq (distinct ne))

/-- With no common condition or no decided value, output the zero colour. -/
def descend (d : Color κ) (t : I → Color κ) : Color κ := by
  classical
  exact if h : ∃ c, hit e D t c then h.choose else d

theorem descend_at (hi : Nonempty I) (hD : p ≤ decoderTruth I κ D)
    (d : Color κ) (t : I → Color κ) (a : Color κ) (ha : hit e D t a) :
    a = descend e D d t := by
  classical
  unfold descend
  split
  · rename_i h
    exact hit_unique e D hi hD ha h.choose_spec
  · rename_i hn
    exact (hn ⟨a, ha⟩).elim

namespace System
variable {S : System.{u}} {τ : Ordinal.{u}}

def descList (S : System.{u}) (d : Color κ) (L : Name B) (j : τ.ToType) : S.Rules κ :=
  fun k => descend e (Raw.read L (j,k)) d

/-- Recover a single common q, a single list index and a partition at
each label input. The entries are forced on the very same q. -/
theorem common (d : Color κ) {L : Name B} (hp : ⊥ < p) (a : S.Target κ)
    (hc : p ≤ ⨆ j : τ.ToType, ⨆ F, S.witness κ L (groundArray B a) j F) :
    ∃ (j : τ.ToType) (q : Below p) (s : S.Key → Index B (Color κ)),
      (∀ k, q.valᶜ ≤ (s k).piece d) ∧
      ∀ x : S.Entry, q.val ≤ atTuple (Raw.read L (j,x.1))
        (fun i => denote (s (S.key x i))) (checked B (a x)) := by
  let A := groundArray B a
  obtain ⟨j,hj⟩ := positivePiece hp hc
  obtain ⟨F,hF⟩ := positivePiece hj inf_le_right
  let q : Below p := ⟨_,hF,inf_le_left.trans inf_le_left⟩
  have hw : q.val ≤ S.witness κ L A j F := inf_le_right
  have hf := hw.trans inf_le_left
  refine ⟨j,q,array d hf,array_off d hf,fun x => ?_⟩
  exact transport (le_top.trans (beq_refl _).ge) (fun i => array_at d hf (S.key x i))
    (le_top.trans (groundArray_read B a x).ge) ((hw.trans inf_le_right).trans (iInf_le _ x))

theorem descList_rep (d : Color κ) {L : Name B} (hp : ⊥ < p)
    (hL : p ≤ S.listType κ τ L) (a : S.Target κ)
    (hc : p ≤ ⨆ j : τ.ToType, ⨆ F, S.witness κ L (groundArray B a) j F) :
    ∃ j : τ.ToType, represents (descList e S d L j) a := by
  obtain ⟨j,q,s,_,hs⟩ := common d hp a hc
  refine ⟨j, fun k => e (q,s k), fun x => ?_⟩
  have hd := ((hL.trans inf_le_right).trans (iInf_le _ j)).trans (iInf_le _ x.1)
  exact descend_at e _ (S.used x.1) hd d _ _ ⟨q,fun i => s (S.key x i), fun _ => rfl, hs x⟩

theorem descList_cover (d : Color κ) {L : Name B} (hp : ⊥ < p)
    (hL : p ≤ S.coversTruth κ τ L) :
    covers (J := τ.ToType) (descList e S d L) := by
  intro a
  have ht := le_himp_iff.mp ((hL.trans inf_le_right).trans (iInf_le _ (groundArray B a)))
  exact descList_rep e d hp (hL.trans inf_le_left) a
    ((le_inf le_rfl (le_top.trans (groundArray_typed B a).ge)).trans ht)

theorem descent (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    (hp : ⊥ < p) (hs : p ≤ S.listTruth B κ τ) : S.ground κ τ := by
  obtain ⟨L,hL⟩ := positivePiece hp hs
  exact ⟨_,descList_cover (compress hκ h _) (zeroColor hκ) hL inf_le_right⟩

/-- Even an individual representation of a fixed ground target, at any index
of any named list, descends whenever it has positive truth value. -/
def individual (S : System.{u}) (κ : Cardinal.{u}) (τ : Ordinal.{u}) (A : Name B) : B :=
  ⨆ L, S.listType κ τ L ⊓ ⨆ j : τ.ToType, ⨆ F, S.witness κ L A j F

theorem individual_bot (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    {a : S.Target κ} (ha : ∀ F, ¬ represents F a) (τ : Ordinal.{u}) :
    S.individual κ τ (groundArray B a) = ⊥ := by
  apply bot_unique
  refine iSup_le fun L => ?_
  by_contra hn
  obtain ⟨j, hj⟩ := descList_rep (compress hκ h _) (zeroColor hκ)
    (lt_of_le_not_ge bot_le hn) (τ := τ) (L := L) inf_le_left a inf_le_right
  exact ha _ hj

end System
end IU1631

#print axioms IU1631.System.common
#print axioms IU1631.System.descList_cover
#print axioms IU1631.System.descent
#print axioms IU1631.System.individual_bot
