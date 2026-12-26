import Square1638
import MoveReads1638

/-! §16.3.8, lines 3474–3496. Fixed distinguished Cohen columns,
one ground decoder per host and no new list index for any witness. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround IU1637Cohen IU1632 IU.Root.Packing
universe u
variable {a b θ : Cardinal.{u}} {J : Type u}

/-- Comparison is made on a single Boolean piece for the two decisions
of one and the same tuple, including its possibly non-ground labels. -/
theorem Trace.compare {p : RO θ} {H : BitTable θ b} {f g : Lab θ b} {d d' : RO θ}
    (h : Trace p H f g d) (h' : Trace p H f g d') : p ⊓ d ≤ d' := by
  conv_rhs => rw [← compl_compl d']
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have cut (r : RO θ) (u : Lab θ b) : r = ⨆ i, r ⊓ u.piece i := by
    rw [← inf_iSup_eq, u.total, inf_top_eq]
  rw [cut (p ⊓ d ⊓ d'ᶜ) f]
  refine iSup_le fun i => ?_
  rw [cut (p ⊓ d ⊓ d'ᶜ ⊓ f.piece i) g]
  refine iSup_le fun k => ?_
  have hp := (h i k).1
  have hn := (h' i k).2
  have reorder : p ⊓ d ⊓ d'ᶜ ⊓ f.piece i ⊓ g.piece k =
      (p ⊓ f.piece i ⊓ g.piece k ⊓ d) ⊓ (p ⊓ f.piece i ⊓ g.piece k ⊓ d'ᶜ) := by
    simp only [inf_assoc,inf_left_comm,inf_comm,inf_idem,inf_left_idem]
  rw [reorder]
  exact (inf_le_inf hp hn).trans_eq inf_compl_eq_bot

abbrev Place (L : Set (Word ℵ₀ θ)) := Retained ℵ₀ (coords L)
abbrev LabelOn (b : Cardinal.{u}) (L : Set (Word ℵ₀ θ)) :=
  {u : Lab θ b // ∀ i, Supported (coords L) (u.piece i)}
abbrev Row (b : Cardinal.{u}) (L : Set (Word ℵ₀ θ)) := Place L × LabelOn b L
abbrev Column (b : Cardinal.{u}) (L : Set (Word ℵ₀ θ)) := Place L × (Slot (ℵ₀ : Cardinal.{u}) → LabelOn b L)

variable {L : Set (Word ℵ₀ θ)}

theorem coding (hb : ℵ₀ ≤ b) (hp : b ^ ℵ₀ = b) (hL : #L ≤ b) :
    Nonempty (Row b L ↪ Slot b) ∧ Nonempty (Column b L ↪ Slot b) := by
  have hs : #(LabelOn b L) ≤ b := names_le hb hp hL
  have hc : #(Slot (ℵ₀ : Cardinal.{u}) → LabelOn b L) ≤ b := by
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right hs).trans_eq hp
  exact ⟨(Cardinal.le_def _ _).mp ((slot_card_pair hb (retained_le hb hL) hs).trans_eq
    (mk_ord_toType _).symm), (Cardinal.le_def _ _).mp
    ((slot_card_pair hb (retained_le hb hL) hc).trans_eq (mk_ord_toType _).symm)⟩

variable (z : Slot b ↪ Word ℵ₀ θ) (H : BitTable θ b)
  (er : Row b L ↪ Slot b) (ec : Column b L ↪ Slot b)

/-- Both codes have to unpack to exactly the same retained condition.
The forcing comparisons take place in the full Boolean algebra so that
no appeal to absoluteness of an unspecified interpretation is needed. -/
def Hit (x y α : Slot b) : Prop :=
  ∃ (q : Place L) (f : LabelOn b L) (g : Slot (ℵ₀ : Cardinal.{u}) → LabelOn b L),
    er (q,f) = x ∧ ec (q,g) = y ∧
    ∀ n, Trace (condition q.val) H f.val (g n).val (bit ℵ₀ (z α,n))

theorem unique_hit {x y α β : Slot b} (h : Hit z H er ec x y α) (k : Hit z H er ec x y β) :
    α = β := by
  obtain ⟨q,f,g,hf,hg,hh⟩ := h
  obtain ⟨q',f',g',hf',hg',hh'⟩ := k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (er.injective (hf.trans hf'.symm))
  have hg'' : g = g' := congrArg Prod.snd (ec.injective (hg.trans hg'.symm))
  subst g'
  exact z.injective (word_eq_of_bits q.val (fun n => (hh n).compare (hh' n)))

def decode (hb : ℵ₀ ≤ b) (x y : Slot b) : Slot b := by
  classical
  exact if h : ∃ α, Hit z H er ec x y α then h.choose else zeroSlot hb

theorem decode_hit (hb : ℵ₀ ≤ b) {x y α : Slot b} (h : Hit z H er ec x y α) :
    decode z H er ec hb x y = α := by
  unfold decode
  split
  · rename_i hk
    exact unique_hit z H er ec hk.choose_spec h
  · rename_i hk
    exact (hk ⟨α,h⟩).elim

/-- One ground decoder, selected in advance, reads every ground array
whose bit request is represented using this host. -/
theorem host_decoder (h : Radii ℵ₀ a b θ) (hpow : b ^ ℵ₀ = b)
    (z : Slot b ↪ Word ℵ₀ θ) (D : Named (RO θ) 2 b Bitslot.{u})
    (U : Set (Word ℵ₀ θ)) (hU : #U ≤ b) (hu : ∀ i k, Supported (coords U) (host D i k)) :
    ∃ F : IU.Root.Packing.Array 2 b (Slot b),
    ∀ A : IU.Root.Packing.Array 2 a (Slot b),
    ∀ (p : Cohen ℵ₀ θ) (f : Slot a → Lab θ b)
      (g : Slot a × Slot (ℵ₀ : Cardinal.{u}) → Lab θ b),
    (∀ x y, Trace (condition p) (host D) (f x) (g y)
      (bit ℵ₀ (z (A (twoRecord x y.1)), y.2))) → ArrayReceives A F := by
  have ha : ℵ₀ ≤ a := (Order.le_succ _).trans h.repeats
  have hb := ha.trans h.guest
  let S := U ∪ Set.range z
  have hS : #S ≤ b := (mk_union_le _ _).trans (add_le_of_le hb hU
    (mk_range_le.trans_eq (mk_ord_toType b)))
  have hθ := h.repeats.trans (h.guest.trans h.host)
  obtain ⟨L,hL,_,hl⟩ := reserve hb h.host hθ S hS
  obtain ⟨⟨er⟩,⟨ec⟩⟩ := coding hb hpow hL
  refine ⟨fun t => decode z (host D) er ec hb (t 0) (t 1), ?_⟩
  intro A p f g ht
  have hd (i k) : Supported (coords S) (host D i k) :=
    (hu i k).mono (Set.preimage_mono Set.subset_union_left)
  have hz (x : Slot a) (y : Slot a × Slot (ℵ₀ : Cardinal.{u})) :
      Supported (coords S) (bit ℵ₀ (z (A (twoRecord x y.1)),y.2)) :=
    supported_bit le_rfl (Or.inr (Set.mem_range_self _))
  have hI : #(Slot a) ≤ b := (mk_ord_toType a).trans_le h.guest
  have hK := slot_card_pair hb hI ((mk_ord_toType ℵ₀).trans_le hb)
  obtain ⟨q,u,v,hu',hv',ht'⟩ := packTrace hb hI hK hl hd hz ht
  let row (x : Slot a) := er (q, ⟨u x, hu' x⟩)
  let col (y : Slot a) := ec (q, fun n => ⟨v (y,n), hv' (y,n)⟩)
  refine ⟨twoRecord row col, fun t => ?_⟩
  change decode z (host D) er ec hb (row (t 0)) (col (t 1)) = A t
  apply decode_hit
  refine ⟨q,⟨u (t 0),hu' (t 0)⟩,fun n => ⟨v (t 1,n),hv' (t 1,n)⟩,rfl,rfl,?_⟩
  intro n
  simpa only [twoRecord_eta] using ht' (t 0) (t 1,n)

/-- The λ × ω bit-column axis fits in λ. The ground list has exactly
one entry per proposed host, irrespective of its cardinality. -/
theorem ground_lower (h : Radii ℵ₀ a b θ) (hpow : b ^ ℵ₀ = b)
    {p : RO θ} (hp : ⊥ < p) {D : J → Named (RO θ) 2 b Bitslot.{u}}
    (hc : Covers a p D) (S : J → Set (Word ℵ₀ θ)) (hS : ∀ j, #(S j) ≤ b)
    (hs : ∀ j i k, Supported (coords (S j)) (host (D j) i k)) : ArrayNumber 2 a b (Slot b) ≤ #J := by
  have ha : ℵ₀ ≤ a := (Order.le_succ _).trans h.repeats
  have hw := word_card le_rfl (h.repeats.trans (h.guest.trans h.host))
  obtain ⟨z⟩ := (Cardinal.le_def (Slot b) (Word ℵ₀ θ)).mp
    ((mk_ord_toType b).trans_le (h.host.trans_eq hw.symm))
  choose F hF using fun j => host_decoder h hpow z (D j) (S j) (hS j) (hs j)
  apply csInf_le'
  refine ⟨Set.range F,mk_range_le,fun A => ?_⟩
  have hI : #(Slot a) ≤ a := (mk_ord_toType a).le
  have hK := slot_card_pair ha hI ((mk_ord_toType ℵ₀).trans_le ha)
  obtain ⟨j,q,f,g,_,ht⟩ := ask hp hc hI hK
    (fun x y => bit ℵ₀ (z (A (twoRecord x y.1)), y.2))
  exact ⟨F j,Set.mem_range_self _,hF j A q f g ht⟩

end IU1638
end
#print axioms IU1638.Trace.compare
#print axioms IU1638.coding
#print axioms IU1638.unique_hit
#print axioms IU1638.host_decoder
#print axioms IU1638.ground_lower
