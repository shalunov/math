module
public import SparseInternalMetric

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.InducedMetric

open SimpleGraph SimpleGraph.Walk EdgeOrientation
open WitnessDecoder (EdgeSlot IncidentSlot pieceEdge_lt_of_members)

section CheapCode

variable {V B : Type u} (S : System V B)

abbrev CheapVertex := (V ⊕ B) ⊕ ((V × Fin 4) ⊕ (EdgeSlot S ⊕ EdgeSlot S))

def orig (x : V) : CheapVertex S := .inl (.inl x)
def idx (b : B) : CheapVertex S := .inl (.inr b)
def leaf (x : V) (i : Fin 4) : CheapVertex S := .inr (.inl (x,i))
def aux (e : EdgeSlot S) : CheapVertex S := .inr (.inr (.inl e))
def tip (e : EdgeSlot S) : CheapVertex S := .inr (.inr (.inr e))

def cheapAdj : CheapVertex S → CheapVertex S → Prop
  | .inl (.inl x),.inr (.inl (y,_)) | .inr (.inl (y,_)),.inl (.inl x) => x = y
  | .inl (.inl x),.inr (.inr (.inr e)) | .inr (.inr (.inr e)),.inl (.inl x) => x ∈ e.2.val
  | .inl (.inr b),.inr (.inr (.inl e)) | .inr (.inr (.inl e)),.inl (.inr b) => b = e.1
  | .inr (.inr (.inl e)),.inr (.inr (.inr f)) | .inr (.inr (.inr f)),.inr (.inr (.inl e)) => e = f
  | _,_ => False

def cheapCode : SimpleGraph (CheapVertex S) where
  Adj := cheapAdj S
  symm.symm := by rintro ((x|b)|(p|(e|f))) ((x'|b')|(p'|(e'|f'))) h <;> exact h
  loopless.irrefl := by rintro ((x|b)|(p|(e|f))) h <;> exact h

def cheapOldStar (x : V) : (cheapCode S).neighborSet (orig S x) ≃ Fin 4 ⊕ IncidentSlot S x where
  toFun
    | ⟨.inr (.inl (_,i)),_⟩ => .inl i
    | ⟨.inr (.inr (.inr e)),h⟩ => .inr ⟨e,h⟩
    | ⟨.inl (.inl _),h⟩ | ⟨.inl (.inr _),h⟩ | ⟨.inr (.inr (.inl _)),h⟩ => h.elim
  invFun
    | .inl i => ⟨leaf S x i,rfl⟩
    | .inr e => ⟨tip S e.val,e.property⟩
  left_inv := by
    rintro ⟨((y|b)|(⟨y,i⟩|(e|f))),h⟩
    · exact h.elim
    · exact h.elim
    · change x = y at h
      subst y
      rfl
    · exact h.elim
    · rfl
  right_inv := by rintro (i|e) <;> rfl

theorem cheap_orig_valency (hFree : CycleFree S.incidence) (x : V) :
    valency (cheapCode S) (orig S x) = valency S.graph x + 4 := by
  classical
  have he := Cardinal.mk_congr ((WitnessDecoder.incidentSlotEquiv S hFree x).trans
    (S.graph.incidenceSetEquivNeighborSet x))
  rw [valency,Cardinal.mk_congr (cheapOldStar S x),Cardinal.mk_sum,
    Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast,he,add_comm]
  rfl

theorem cheap_orig_ge4 (hFree : CycleFree S.incidence) (x : V) :
    (4 : Cardinal.{u}) ≤ valency (cheapCode S) (orig S x) := by
  rw [cheap_orig_valency S hFree]
  exact le_add_self

def cheapIdxRead (b : B) : (cheapCode S).neighborSet (idx S b) → (S.piece b).edgeSet
  | ⟨.inr (.inr (.inl ⟨c,e⟩)),h⟩ => cast (congrArg (fun b => ↥((S.piece b).edgeSet)) (show b = c from h).symm) e
  | ⟨.inl (.inl _),h⟩ | ⟨.inl (.inr _),h⟩ | ⟨.inr (.inl _),h⟩ |
    ⟨.inr (.inr (.inr _)),h⟩ => h.elim

theorem cheapIdxRead_spec (b : B) (e : (cheapCode S).neighborSet (idx S b)) :
    e.val = aux S ⟨b,cheapIdxRead S b e⟩ := by
  rcases e with ⟨((x|d)|(p|(q|f))),h⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · obtain ⟨c,e⟩ := q
    change b = c at h
    subst c
    rfl
  · exact h.elim

noncomputable def cheapIndexStar (b : B) : (cheapCode S).neighborSet (idx S b) ≃ (S.piece b).edgeSet :=
  Equiv.ofBijective (cheapIdxRead S b) ⟨by
    intro e f h
    apply Subtype.ext
    exact (cheapIdxRead_spec S b e).trans ((congrArg (fun d => aux S ⟨b,d⟩) h).trans (cheapIdxRead_spec S b f).symm),
    fun e => ⟨⟨aux S ⟨b,e⟩,rfl⟩,rfl⟩⟩

theorem cheap_idx_valency (b : B) :
    valency (cheapCode S) (idx S b) = Cardinal.mk (S.piece b).edgeSet :=
  Cardinal.mk_congr (cheapIndexStar S b)

theorem cheap_leaf_neighbors (x : V) (i : Fin 4) (v : CheapVertex S) :
    (cheapCode S).Adj (leaf S x i) v ↔ v = orig S x := by
  cases v with
  | inl t => cases t <;> simp [cheapCode,cheapAdj,leaf,orig]
  | inr t => cases t <;> simp [cheapCode,cheapAdj,leaf,orig]

theorem cheap_aux_neighbors (e : EdgeSlot S) (v : CheapVertex S) :
    (cheapCode S).Adj (aux S e) v ↔ v = tip S e ∨ v = idx S e.1 := by
  rcases v with ((x|b)|(p|(f|g))) <;> simp [cheapCode,cheapAdj,aux,tip,idx,eq_comm]

theorem cheap_tip_neighbors (e : EdgeSlot S) (v : CheapVertex S) :
    (cheapCode S).Adj (tip S e) v ↔ v = orig S (left e.2) ∨ v = orig S (right e.2) ∨ v = aux S e := by
  rcases v with ((x|b)|(p|(f|g))) <;>
    simp [cheapCode,cheapAdj,tip,orig,aux,EdgeOrientation.mem_iff,eq_comm]

theorem finite_star_eq_one {W : Type u} {G : SimpleGraph W} {v a : W}
    (h : ∀ w, G.Adj v w ↔ w = a) : valency G v = 1 := by
  let f : G.neighborSet v ≃ PUnit.{u+1} :=
    ⟨fun _ => PUnit.unit,fun _ => ⟨a,(h a).mpr rfl⟩,fun w => Subtype.ext ((h w.val).mp w.property).symm,
      fun _ => rfl⟩
  exact (Cardinal.mk_congr f).trans Cardinal.mk_punit

theorem finite_star_eq_two {W : Type u} {G : SimpleGraph W} {v a b : W}
    (hn : a ≠ b) (h : ∀ w, G.Adj v w ↔ w = a ∨ w = b) : valency G v = 2 := by
  let f : Fin 2 → G.neighborSet v := fun i => if i = 0 then ⟨a,(h a).mpr (.inl rfl)⟩
    else ⟨b,(h b).mpr (.inr rfl)⟩
  have hi : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [f] at he ⊢
    · exact hn (congrArg Subtype.val he)
    · exact hn (congrArg Subtype.val he.symm)
  have hs : Function.Surjective f := by
    rintro ⟨w,hw⟩
    rcases (h w).mp hw with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have he := Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective f ⟨hi,hs⟩⟩
  simpa only [Cardinal.mk_fin,Cardinal.lift_natCast,Cardinal.lift_ofNat,Cardinal.lift_uzero,Nat.cast_ofNat,valency] using he.symm

theorem finite_star_eq_three {W : Type u} {G : SimpleGraph W} {v a b c : W}
    (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (h : ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c) : valency G v = 3 := by
  let f : Fin 3 → G.neighborSet v := fun i => if i = 0 then ⟨a,(h a).mpr (.inl rfl)⟩
    else if i = 1 then ⟨b,(h b).mpr (.inr (.inl rfl))⟩ else ⟨c,(h c).mpr (.inr (.inr rfl))⟩
  have hi : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [f] at he ⊢
    · exact ha (congrArg Subtype.val he)
    · exact hb (congrArg Subtype.val he)
    · exact ha (congrArg Subtype.val he.symm)
    · exact hc (congrArg Subtype.val he)
    · exact hb (congrArg Subtype.val he.symm)
    · exact hc (congrArg Subtype.val he.symm)
  have hs : Function.Surjective f := by
    rintro ⟨w,hw⟩
    rcases (h w).mp hw with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have he := Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective f ⟨hi,hs⟩⟩
  simpa only [Cardinal.mk_fin,Cardinal.lift_natCast,Cardinal.lift_ofNat,Cardinal.lift_uzero,Nat.cast_ofNat,valency] using he.symm

theorem cheap_leaf_valency (x : V) (i : Fin 4) : valency (cheapCode S) (leaf S x i) = 1 :=
  finite_star_eq_one (cheap_leaf_neighbors S x i)

theorem cheap_aux_valency (e : EdgeSlot S) : valency (cheapCode S) (aux S e) = 2 :=
  finite_star_eq_two (by simp [tip,idx]) (cheap_aux_neighbors S e)

theorem cheap_tip_valency (e : EdgeSlot S) : valency (cheapCode S) (tip S e) = 3 :=
  finite_star_eq_three (fun h => (adjacent e.2).ne (Sum.inl.inj (Sum.inl.inj h)))
    (by simp [aux]) (by simp [aux]) (cheap_tip_neighbors S e)

#print axioms cheap_orig_valency
#print axioms cheap_tip_valency


theorem cheap_code_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hFree : CycleFree S.incidence)
    (hV : Cardinal.mk V ≤ κ) (hB : Cardinal.mk B ≤ κ) : Cardinal.mk (CheapVertex S) ≤ κ := by
  have hs : Cardinal.mk (EdgeSlot S) ≤ κ := by
    let e : EdgeSlot S ↪ (WitnessDecoder.CodeVertex S) := ⟨fun z => .inr (.inr z),
      fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
    exact (Cardinal.mk_le_of_injective e.injective).trans (WitnessDecoder.mk_code_le S hκ hFree hV hB)
  have hL : Cardinal.mk (V × Fin 4) ≤ κ := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast]
    exact (mul_le_mul' hV ((Cardinal.natCast_lt_aleph0 (n := 4)).le.trans hκ)).trans_eq
      (Cardinal.mul_eq_self hκ)
  have plus {a b : Cardinal.{u}} (ha : a ≤ κ) (hb : b ≤ κ) : a + b ≤ κ :=
    (add_le_add ha hb).trans_eq (Cardinal.add_eq_self hκ)
  simp only [CheapVertex,Cardinal.mk_sum,Cardinal.lift_id]
  exact plus (plus hV hB) (plus hL (plus hs hs))

theorem cheap_code_strict_cap {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hFree : CycleFree S.incidence)
    (hV : ∀ x, valency S.graph x < κ) (hB : ∀ b, Cardinal.mk (S.members b) < κ) :
    ∀ x, valency (cheapCode S) x < κ := by
  rintro ((x|b)|(⟨x,l⟩|(e|e)))
  · change valency (cheapCode S) (orig S x) < κ
    rw [cheap_orig_valency S hFree]
    have hm : max (valency S.graph x) ℵ₀ < κ := max_lt (hV x) hκ
    exact ((add_le_add (le_max_left _ _) ((Cardinal.natCast_lt_aleph0 (n := 4)).le.trans
      (le_max_right _ _))).trans_eq (Cardinal.add_eq_self (le_max_right _ _))).trans_lt hm
  · change valency (cheapCode S) (idx S b) < κ
    rw [cheap_idx_valency]
    exact pieceEdge_lt_of_members S hκ (hB b)
  · change valency (cheapCode S) (leaf S x l) < κ
    rw [cheap_leaf_valency]
    exact Cardinal.one_lt_aleph0.trans hκ
  · change valency (cheapCode S) (aux S e) < κ
    rw [cheap_aux_valency]
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).trans hκ
  · change valency (cheapCode S) (tip S e) < κ
    rw [cheap_tip_valency]
    exact (Cardinal.natCast_lt_aleph0 (n := 3)).trans hκ

def ThreeRound {X : Type u} (G : SimpleGraph X) : Prop :=
  ∃ r : X → Fin 3, (∀ ⦃x y⦄, G.Adj x y → r x ≠ r y) ∧
    ∀ x, {y | G.Adj x y ∧ r y < r x}.Finite

def codeRound : CheapVertex S → Fin 3
  | .inl _ => 0
  | .inr (.inl _) | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 2

theorem cheap_code_threeRound : ThreeRound (cheapCode S) := by
  refine ⟨codeRound S,?_,?_⟩
  · rintro ((x|b)|(p|(e|f))) ((y|c)|(q|(g|j))) h <;>
      try exact h.elim
    all_goals simp [codeRound]
  · rintro ((x|b)|(⟨x,l⟩|(e|e)))
    · convert Set.finite_empty using 1
      ext z
      simp [codeRound]
    · convert Set.finite_empty using 1
      ext z
      simp [codeRound]
    · let hf : Finite ((cheapCode S).neighborSet (leaf S x l)) := Cardinal.mk_lt_aleph0_iff.mp
        ((cheap_leaf_valency S x l).trans_lt Cardinal.one_lt_aleph0)
      exact (Set.toFinite ((cheapCode S).neighborSet (leaf S x l))).subset (fun _ h => h.1)
    · let hf : Finite ((cheapCode S).neighborSet (aux S e)) := Cardinal.mk_lt_aleph0_iff.mp
        ((cheap_aux_valency S e).trans_lt (Cardinal.natCast_lt_aleph0 (n := 2)))
      exact (Set.toFinite ((cheapCode S).neighborSet (aux S e))).subset (fun _ h => h.1)
    · let hf : Finite ((cheapCode S).neighborSet (tip S e)) := Cardinal.mk_lt_aleph0_iff.mp
        ((cheap_tip_valency S e).trans_lt (Cardinal.natCast_lt_aleph0 (n := 3)))
      exact (Set.toFinite ((cheapCode S).neighborSet (tip S e))).subset (fun _ h => h.1)

#print axioms cheap_code_threeRound

end CheapCode

section CheapDecode
variable {W : Type u} (H : SimpleGraph W)

/-- The cheap witness uses only degree tests (no old-old host edge). -/
structure CheapWitness (t z b x y : W) : Prop where
  tipThree : valency H t = 3
  auxTwo : valency H z = 2
  leftHigh : 4 ≤ valency H x
  rightHigh : 4 ≤ valency H y
  neEnds : x ≠ y
  neIndexTip : b ≠ t
  tipMem : ∀ v, H.Adj t v ↔ v = x ∨ v = y ∨ v = z
  auxMem : ∀ v, H.Adj z v ↔ v = t ∨ v = b

theorem CheapWitness.swap {t z b x y : W} (h : CheapWitness H t z b x y) :
    CheapWitness H t z b y x :=
  ⟨h.tipThree,h.auxTwo,h.rightHigh,h.leftHigh,h.neEnds.symm,h.neIndexTip,
    fun v => (h.tipMem v).trans (by tauto),h.auxMem⟩

theorem four_not_le_two : ¬((4 : Cardinal.{u}) ≤ 2) := by
  exact_mod_cast (show ¬(4 : ℕ) ≤ 2 by decide)

theorem CheapWitness.local_unique {t z z' b b' x y y' : W}
    (a : CheapWitness H t z b x y) (c : CheapWitness H t z' b' x y') :
    b = b' ∧ y = y' := by
  have hz : z' = z := by
    rcases (a.tipMem z').mp ((c.tipMem z').mpr (.inr (.inr rfl))) with h|h|h
    · exact (four_not_le_two ((show (4 : Cardinal.{u}) ≤ valency H z' from h.symm ▸ a.leftHigh).trans_eq c.auxTwo)).elim
    · exact (four_not_le_two ((show (4 : Cardinal.{u}) ≤ valency H z' from h.symm ▸ a.rightHigh).trans_eq c.auxTwo)).elim
    · exact h
  subst z'
  have hy : y' = y := by
    rcases (a.tipMem y').mp ((c.tipMem y').mpr (.inr (.inl rfl))) with h|h|h
    · exact (c.neEnds h.symm).elim
    · exact h
    · exact (four_not_le_two ((show (4 : Cardinal.{u}) ≤ valency H z from h ▸ c.rightHigh).trans_eq a.auxTwo)).elim
  have hb : b' = b := by
    rcases (a.auxMem b').mp ((c.auxMem b').mpr (.inr rfl)) with h|h
    · exact (c.neIndexTip h).elim
    · exact h
  exact ⟨hb.symm,hy.symm⟩

def cheapDecodedPiece (b : W) : SimpleGraph W where
  Adj x y := ∃ t z, CheapWitness H t z b x y
  symm.symm := fun _ _ ⟨t,z,h⟩ => ⟨t,z,h.swap H⟩
  loopless.irrefl := fun _ ⟨_,_,h⟩ => h.neEnds rfl

def cheapDecoded : System W W where
  members b := (cheapDecodedPiece H b).support
  piece := cheapDecodedPiece H
  supported := fun h => ⟨⟨_,h⟩,⟨_,h.symm⟩⟩

def cheapWitnessesAt (x : W) : Set W := {t | ∃ z b y, CheapWitness H t z b x y}

theorem cheapWitnesses_adj (x : W) : cheapWitnessesAt H x ⊆ H.neighborSet x := by
  rintro t ⟨z,b,y,h⟩
  exact ((h.tipMem x).mpr (.inl rfl)).symm

noncomputable def cheapPacketToWitness (x : W) :
    (cheapDecoded H).DegreePacket x ↪ cheapWitnessesAt H x := by
  let t (p : (cheapDecoded H).DegreePacket x) : W := p.2.property.choose
  let z (p : (cheapDecoded H).DegreePacket x) : W := p.2.property.choose_spec.choose
  have h (p : (cheapDecoded H).DegreePacket x) : CheapWitness H (t p) (z p) p.1 x p.2.val :=
    p.2.property.choose_spec.choose_spec
  refine ⟨fun p => ⟨t p,z p,p.1,p.2.val,h p⟩,?_⟩
  rintro ⟨b,y⟩ ⟨c,y'⟩ he
  have ht := congrArg (fun w : cheapWitnessesAt H x => w.val) he
  change t ⟨b,y⟩ = t ⟨c,y'⟩ at ht
  have hc := h ⟨c,y'⟩
  rw [← ht] at hc
  obtain ⟨hbc,hy⟩ := (h ⟨b,y⟩).local_unique H hc
  change b = c at hbc
  subst c
  have he' : y = y' := Subtype.ext hy
  subst y'
  rfl

theorem cheap_packet_le_actual (x : W) :
    Cardinal.mk ((cheapDecoded H).DegreePacket x) ≤ Cardinal.mk (cheapWitnessesAt H x) :=
  Cardinal.mk_le_of_injective (cheapPacketToWitness H x).injective

theorem cheap_packet_le_ambient (x : W) :
    Cardinal.mk ((cheapDecoded H).DegreePacket x) ≤ valency H x :=
  (cheap_packet_le_actual H x).trans (Cardinal.mk_subtype_le_of_subset (cheapWitnesses_adj H x))

abbrev AuxAt (b : W) := {z : H.neighborSet b // valency H z.val = 2}
abbrev TipAt (z : W) := {t : H.neighborSet z // valency H t.val = 3}
abbrev Route (b : W) := Σ z : AuxAt H b, Σ t : TipAt H z.val.val,H.neighborSet t.val.val

noncomputable def endpointToRoute (b : W) : (cheapDecoded H).members b ↪ Route H b := by
  let y (p : (cheapDecoded H).members b) := p.property.choose
  let t (p : (cheapDecoded H).members b) := p.property.choose_spec.choose
  let z (p : (cheapDecoded H).members b) := p.property.choose_spec.choose_spec.choose
  have h (p : (cheapDecoded H).members b) : CheapWitness H (t p) (z p) b p.val (y p) :=
    p.property.choose_spec.choose_spec.choose_spec
  refine ⟨fun p => ⟨⟨⟨z p,((h p).auxMem b |>.mpr (.inr rfl)).symm⟩,(h p).auxTwo⟩,
    ⟨⟨t p,(h p).auxMem (t p) |>.mpr (.inl rfl)⟩,(h p).tipThree⟩,
    ⟨p.val,(h p).tipMem p.val |>.mpr (.inl rfl)⟩⟩,?_⟩
  intro p q he
  exact Subtype.ext (congrArg (fun r : Route H b => r.2.2.val) he)

theorem cheap_members_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (b : W)
    (hB : valency H b < κ) : Cardinal.mk ((cheapDecoded H).members b) < κ := by
  let m := max (valency H b) ℵ₀
  have hm : m < κ := max_lt hB hκ
  have zC : Cardinal.mk (AuxAt H b) ≤ m :=
    (Cardinal.mk_subtype_le _).trans (le_max_left _ _)
  have tC (z : AuxAt H b) : Cardinal.mk (TipAt H z.val.val) ≤ m :=
    (Cardinal.mk_subtype_le _).trans (z.property.le.trans
      ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans (le_max_right _ _)))
  have hP (z : AuxAt H b) (t : TipAt H z.val.val) : Cardinal.mk (H.neighborSet t.val.val) ≤ m :=
    t.property.le.trans ((Cardinal.natCast_lt_aleph0 (n := 3)).le.trans (le_max_right _ _))
  have hSum (z : AuxAt H b) : Cardinal.mk (Σ t : TipAt H z.val.val,H.neighborSet t.val.val) ≤ m := by
    rw [Cardinal.mk_sigma]
    apply (Cardinal.sum_le_sum _ _ (hP z)).trans
    rw [Cardinal.sum_const']
    exact (mul_le_mul' (tC z) le_rfl).trans_eq (Cardinal.mul_eq_self (le_max_right _ _))
  have hRoute : Cardinal.mk (Route H b) ≤ m := by
    rw [Cardinal.mk_sigma]
    apply (Cardinal.sum_le_sum _ _ hSum).trans
    rw [Cardinal.sum_const']
    exact (mul_le_mul' zC le_rfl).trans_eq (Cardinal.mul_eq_self (le_max_right _ _))
  exact ((Cardinal.mk_le_of_injective (endpointToRoute H b).injective).trans hRoute).trans_lt hm

#print axioms cheap_packet_le_ambient
#print axioms cheap_members_lt

end CheapDecode


section CodeEmbedding

variable {V B W : Type u} {K : SimpleGraph V} {H : SimpleGraph W}

theorem mapped_finite_star (f : K ↪g H) (hf : PreservesValency K H f) (x : V)
    (h : valency K x < ℵ₀) (z : W) :
    H.Adj (f x) z ↔ ∃ y : V, K.Adj x y ∧ f y = z := by
  let hF : Finite (K.neighborSet x) := Cardinal.mk_lt_aleph0_iff.mp h
  have hx := fillsStar_of_finite K H f.toHom f.injective hf x
  exact (Set.ext_iff.mp hx z).symm

theorem CheapWitness.map {t z b x y : V} (h : CheapWitness K t z b x y)
    (f : K ↪g H) (hf : PreservesValency K H f) :
    CheapWitness H (f t) (f z) (f b) (f x) (f y) := by
  refine ⟨(hf t).symm.trans h.tipThree,(hf z).symm.trans h.auxTwo,
    h.leftHigh.trans_eq (hf x),h.rightHigh.trans_eq (hf y),f.injective.ne h.neEnds,
    f.injective.ne h.neIndexTip,?_,?_⟩
  · intro v
    rw [mapped_finite_star f hf t (h.tipThree.trans_lt (Cardinal.natCast_lt_aleph0 (n := 3)))]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rcases (h.tipMem u).mp hu with rfl|rfl|rfl <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨x,(h.tipMem x).mpr (.inl rfl),rfl⟩
      · exact ⟨y,(h.tipMem y).mpr (.inr (.inl rfl)),rfl⟩
      · exact ⟨z,(h.tipMem z).mpr (.inr (.inr rfl)),rfl⟩
  · intro v
    rw [mapped_finite_star f hf z (h.auxTwo.trans_lt (Cardinal.natCast_lt_aleph0 (n := 2)))]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rcases (h.auxMem u).mp hu with rfl|rfl <;> simp
    · rintro (rfl|rfl)
      · exact ⟨t,(h.auxMem t).mpr (.inl rfl),rfl⟩
      · exact ⟨b,(h.auxMem b).mpr (.inr rfl),rfl⟩

variable (S : System V B) (hFree : CycleFree S.incidence)

include hFree in
theorem cheap_own_witness (e : EdgeSlot S) :
    CheapWitness (cheapCode S) (tip S e) (aux S e) (idx S e.1)
      (orig S (left e.2)) (orig S (right e.2)) :=
  ⟨cheap_tip_valency S e,cheap_aux_valency S e,cheap_orig_ge4 S hFree _,
    cheap_orig_ge4 S hFree _,fun h => (EdgeOrientation.ne e.2) (Sum.inl.inj (Sum.inl.inj h)),
    by simp [idx,tip],cheap_tip_neighbors S e,cheap_aux_neighbors S e⟩

variable (f : cheapCode S ↪g H) (hf : PreservesValency (cheapCode S) H f)

include hFree hf

theorem cheap_map_edge {b : B} {x y : V} (h : (S.piece b).Adj x y) :
    ((cheapDecoded H).piece (f (idx S b))).Adj (f (orig S x)) (f (orig S y)) := by
  let e : EdgeSlot S := ⟨b,midpoint h⟩
  have hw := (cheap_own_witness S hFree e).map f hf
  have he : s(x,y) = s(left e.2,right e.2) := represent e.2
  rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact ⟨f (tip S e),f (aux S e),by rw [hx,hy]; exact hw⟩
  · exact ⟨f (tip S e),f (aux S e),by rw [hx,hy]; exact hw.swap H⟩

theorem cheap_finite_witness_le (x : V) (h : valency S.graph x < ℵ₀) :
    Cardinal.mk (cheapWitnessesAt H (f (orig S x))) ≤ valency S.graph x := by
  let fromIncident (e : IncidentSlot S x) := f (tip S e.val)
  have hSub : cheapWitnessesAt H (f (orig S x)) ⊆ Set.range fromIncident := by
    rintro t ⟨z,b,y,ht⟩
    have hfin : valency (cheapCode S) (orig S x) < ℵ₀ := by
      rw [cheap_orig_valency S hFree]
      exact Cardinal.add_lt_aleph0 h (Cardinal.natCast_lt_aleph0 (n := 4))
    have hu := ((mapped_finite_star f hf (orig S x) hfin t).mp ((ht.tipMem _).mpr (.inl rfl)).symm)
    obtain ⟨u,hu,he⟩ := hu
    rcases u with ((q|c)|(⟨w,i⟩|(e|e)))
    · exact hu.elim
    · exact hu.elim
    · have h' : valency H (f (leaf S w i)) = 1 := (hf _).symm.trans (cheap_leaf_valency S w i)
      change f (leaf S w i) = t at he
      rw [he,ht.tipThree] at h'
      exact (by exact_mod_cast (show (3 : ℕ) ≠ 1 by decide) : (3 : Cardinal.{u}) ≠ 1) h' |>.elim
    · exact hu.elim
    · exact ⟨⟨e,hu⟩,he⟩
  classical
  have hSize := Cardinal.mk_congr ((WitnessDecoder.incidentSlotEquiv S hFree x).trans
    (S.graph.incidenceSetEquivNeighborSet x))
  exact (Cardinal.mk_subtype_le_of_subset hSub).trans (Cardinal.mk_range_le.trans_eq hSize)

theorem cheap_packet_on_orig (x : V) :
    Cardinal.mk ((cheapDecoded H).DegreePacket (f (orig S x))) ≤ valency S.graph x := by
  by_cases h : ℵ₀ ≤ valency S.graph x
  · have he : valency H (f (orig S x)) = valency S.graph x :=
      (hf _).symm.trans ((cheap_orig_valency S hFree x).trans
        (show valency S.graph x + 4 = _ from Cardinal.add_nat_eq 4 h))
    exact (cheap_packet_le_ambient H _).trans_eq he
  · exact (cheap_packet_le_actual H _).trans (cheap_finite_witness_le S hFree f hf x (lt_of_not_ge h))

theorem cheap_inf_of_ambient_high (x : V)
    (h : ¬SplitCompletion.finiteAmbient H (f (orig S x))) : ℵ₀ ≤ valency S.graph x := by
  by_contra! hx
  apply h
  unfold SplitCompletion.finiteAmbient
  rw [← hf _,cheap_orig_valency S hFree]
  exact Cardinal.add_lt_aleph0 hx (Cardinal.natCast_lt_aleph0 (n := 4))

#print axioms cheap_map_edge
#print axioms cheap_packet_on_orig

end CodeEmbedding


section FillLocal
open SplitCompletion InternalMetric

variable {V B W : Type u} (S : System V B) {H : SimpleGraph W}
    (f : cheapCode S ↪g H)

def filled : System V B where
  members := S.members
  piece b := {
    Adj x y := x ∈ S.members b ∧ y ∈ S.members b ∧
      ((cheapDecoded H).piece (f (idx S b))).Adj (f (orig S x)) (f (orig S y))
    symm.symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
    loopless.irrefl := fun _ h => h.2.2.ne rfl }
  supported := fun h => ⟨h.1,h.2.1⟩

variable (hFree : CycleFree S.incidence) (hf : PreservesValency (cheapCode S) H f)
include hFree hf

theorem fill_piece_le (b : B) : S.piece b ≤ (filled S f).piece b :=
  fun _ _ h => ⟨(S.supported h).1,(S.supported h).2,cheap_map_edge S hFree f hf h⟩

theorem fill_graph_le : S.graph ≤ (filled S f).graph := by
  intro x y h
  obtain ⟨b,hb⟩ := iSup_adj.mp h
  exact iSup_adj.mpr ⟨b,fill_piece_le S f hFree hf b hb⟩

/-- Fill only inside the old pieces with actual witness edges. This leaves
incidence unchanged; it makes the map reflect local edges by construction. -/
def fillMap (hn : WitnessDecoder.NonisolatedMembers S) : (filled S f).Map (cheapDecoded H) where
  point := ⟨fun x => f (orig S x),fun _ _ he => Sum.inl.inj (Sum.inl.inj (f.injective he))⟩
  tag := ⟨fun b => f (idx S b),fun _ _ he => Sum.inr.inj (Sum.inl.inj (f.injective he))⟩
  mapMem := by
    intro b x hx
    obtain ⟨y,hy⟩ := hn b x hx
    exact ⟨f (orig S y),cheap_map_edge S hFree f hf hy⟩
  mapEdge := fun h => h.2.2
  reflectEdge := fun hx hy h => ⟨hx,hy,h⟩

theorem fill_valency_eq (hn : WitnessDecoder.NonisolatedMembers S) (x : V) :
    valency (filled S f).graph x = valency S.graph x := by
  apply le_antisymm _ (all_neighbor_degree_mono (fill_graph_le S f hFree hf) x)
  let e := fillMap S f hFree hf hn
  let j := e.graphHom
  have hi : Function.Injective (j.mapNeighborSet x) :=
    fun _ _ he => Subtype.ext (e.point.injective (congrArg Subtype.val he))
  exact (Cardinal.mk_le_of_injective hi).trans
    (((cheapDecoded H).valency_le_degreePacket _).trans (cheap_packet_on_orig S hFree f hf x))

theorem fill_diameter (h : DiameterTwo S) : DiameterTwo (filled S f) :=
  fun b x y hx hy => (edist_anti (fill_piece_le S f hFree hf b)).trans (h b x y hx hy)

theorem fill_nonisolated (h : WitnessDecoder.NonisolatedMembers S) :
    WitnessDecoder.NonisolatedMembers (filled S f) := by
  intro b x hx
  obtain ⟨y,hy⟩ := h b x hx
  exact ⟨y,fill_piece_le S f hFree hf b hy⟩

omit S f hFree hf in
theorem fill_low_piece {G : SimpleGraph V} (hMin : InternalMinDegree G)
    (f : cheapCode (OrdinaryBlocks.system G) ↪g H)
    (hf : PreservesValency (cheapCode (OrdinaryBlocks.system G)) H f) :
    EveryLowPieceIsEdge (cheapDecoded H) (finiteAmbient H)
      (fillMap (OrdinaryBlocks.system G) f (OrdinaryBlocks.incidence_cycleFree G)
        hf (trueBlock_sup_hasNeighborhood G)) := by
  let S := OrdinaryBlocks.system G
  let hI := OrdinaryBlocks.incidence_cycleFree G
  intro b hb
  obtain ⟨x,hx,hfx⟩ := hb
  have hs : ¬Nontrivial (OrdinaryBlocks.piece G b).edgeSet := by
    intro hn
    let K := OrdinaryBlocks.piece G b
    have hh : ℵ₀ ≤ valency (K.induce K.support) ⟨x,hx⟩ :=
      hMin K (OrdinaryBlocks.piece_maximal G b) (nontrivial_tag_no_bridge hn) ⟨x,hx⟩
    rw [valency_induce_support_eq] at hh
    have hV := hh.trans (all_neighbor_degree_mono (S.piece_le b) x)
    change valency H (f (orig S x)) < ℵ₀ at hfx
    rw [← hf _,cheap_orig_valency S hI] at hfx
    exact ((hV.trans le_self_add).not_gt hfx)
  obtain ⟨p⟩ := singleton_piece_data hs
  exact ⟨⟨p.left,p.right,fill_piece_le S f hI hf b p.edge,p.member⟩⟩

abbrev cheapCompleted (H : SimpleGraph W) := splitComplete (cheapDecoded H) (finiteAmbient H)

omit S f hFree hf in
theorem cheapCompleted_receives_ordinary {G : SimpleGraph V} (hConn : G.Connected)
    (hTwo : DiameterTwo (OrdinaryBlocks.system G)) (hMin : InternalMinDegree G)
    (f : cheapCode (OrdinaryBlocks.system G) ↪g H)
    (hf : PreservesValency (cheapCode (OrdinaryBlocks.system G)) H f) :
    WeakValencyEmbedding G (Unfold.allStartGraph (cheapCompleted H)) := by
  let S := OrdinaryBlocks.system G
  let hF := OrdinaryBlocks.incidence_cycleFree G
  let hN := trueBlock_sup_hasNeighborhood G
  let R := filled S f
  let e := fillMap S f hF hf hN
  have hEq : S.graph = G := OrdinaryBlocks.system_graph G
  have hS : S.graph.Connected := hEq.symm ▸ hConn
  have hInc : R.incidence.Preconnected := (WitnessDecoder.incidence_preconnected S hS.preconnected fun b => by
    obtain ⟨x,_,hx,_,_⟩ := OrdinaryBlocks.tag_two_points G b
    exact ⟨x,hx⟩)
  have hL := fill_low_piece hMin f hf
  have hOld (x : V) : Cardinal.mk ((cheapDecoded H).DegreePacket (e.point x)) ≤ valency R.graph x :=
    (cheap_packet_on_orig S hF f hf x).trans_eq (fill_valency_eq S f hF hf hN x).symm
  have hInf (x : V) (h : ¬finiteAmbient H (e.point x)) : ℵ₀ ≤ valency R.graph x :=
    (cheap_inf_of_ambient_high S hF f hf x h).trans_eq (fill_valency_eq S f hF hf hN x).symm
  let inc : S.graph →g R.graph := Hom.ofLE (fill_graph_le S f hF hf)
  obtain ⟨g,hgd,hgv⟩ := splitUnfold_metric_embedding (cheapDecoded H) (finiteAmbient H) e hL
    (fill_nonisolated S f hF hf hN) hInc hF (hS.preconnected.mono (fill_graph_le S f hF hf))
    (fill_diameter S f hF hf hTwo) (Classical.choice hConn.nonempty) hOld hInf
  have h : WeakValencyEmbedding S.graph (Unfold.allStartGraph (cheapCompleted H)) :=
    ⟨g.toHom.comp inc,g.injective.comp Function.injective_id,
      fun x => (fill_valency_eq S f hF hf hN x).symm.trans (hgv x)⟩
  rwa [hEq] at h

#print axioms fill_valency_eq
#print axioms cheapCompleted_receives_ordinary

end FillLocal


section Endpoints
open OrdinaryBlocks SplitCompletion InternalMetric SparseConnector Unfold

variable {U V W : Type u}

theorem threeRound_iso {F : SimpleGraph U} {G : SimpleGraph V}
    (e : F ≃g G) (h : ThreeRound F) : ThreeRound G := by
  obtain ⟨r,hr,hfinite⟩ := h
  refine ⟨fun y => r (e.symm y),fun _ _ hy => hr (e.symm.toHom.map_adj hy),?_⟩
  intro y
  apply ((hfinite (e.symm y)).image e).subset
  intro x hx
  exact ⟨e.symm x,⟨e.symm.toHom.map_adj hx.1,hx.2⟩,e.apply_symm_apply x⟩

abbrev ThreeRoundGraph (κ : Cardinal.{u}) := {G : CappedGraph κ // ThreeRound G.val.graph}

def ThreeRoundCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : ThreeRoundGraph κ) (H : CappedGraph κ) => UnrootedValMode false G.val.val H.val) q

theorem cheapCompleted_packet_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {H : SimpleGraph V} (hCap : ∀ x, valency H x < κ) (x : Vertex (V := V) (B := V)) :
    Cardinal.mk ((cheapCompleted H).DegreePacket x) < κ := by
  rcases x with (x|⟨x,n⟩)
  · exact (old_packet_le_budget (cheapDecoded H) (finiteAmbient H) x
      (cheap_packet_le_ambient H x) (fun h => le_of_not_gt h)).trans_lt (hCap x)
  · exact hub_packet_lt (cheapDecoded H) (finiteAmbient H) hκ x n (cheap_members_lt H hκ x (hCap x))

theorem cheapCompleted_size_budget {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {H : SimpleGraph V} (hV : Cardinal.mk V ≤ κ) (hCap : ∀ x, valency H x < κ) :
    Cardinal.mk (Σ r : Vertex (V := V) (B := V), PointCopy (cheapCompleted H) r) ≤ κ :=
  allStart_size _ hκ.le (splitComplete_vertex_size hκ.le hV hV)
    (splitComplete_label_size _ _ hκ hV (fun x => cheap_members_lt H hκ x (hCap x)))

abbrev LargeCheapStart {κ : Cardinal.{u}} (H : CappedGraph κ) :=
  {r : Vertex (V := H.val.verts) (B := H.val.verts) //
    Cardinal.mk (PointCopy (cheapCompleted H.val.graph) r) = κ}

theorem internal_host_for_cheap {κ : Cardinal.{u}} (hκ : κ.IsSingular) (H : CappedGraph κ) :
    ∃ Y : InternalSparseBase κ, ∀ r : LargeCheapStart H,
      ∃ f : (copiedSystem (cheapCompleted H.val.graph) r.val).graph ↪g Y.val.val.graph,
        PreservesValency (copiedSystem (cheapCompleted H.val.graph) r.val).graph Y.val.val.graph f := by
  let T := cheapCompleted H.val.graph
  let A (r : LargeCheapStart H) := (copiedSystem T r.val).graph
  have hlt := singular_aleph0_lt hκ
  have hV : Cardinal.mk (Vertex (V := H.val.verts) (B := H.val.verts)) ≤ κ :=
    splitComplete_vertex_size hκ.aleph0_le H.val.cardVertsLe H.val.cardVertsLe
  have hI : Cardinal.mk (LargeCheapStart H) ≤ κ := (Cardinal.mk_subtype_le _).trans hV
  have hN := splitComplete_nonseparable (cheapDecoded H.val.graph) (finiteAmbient H.val.graph)
  have hAC (r : LargeCheapStart H) : (A r).Connected :=
    copied_graph_connected r.val (copied_nonseparable T r.val (fun _ => rfl) hN) (fun _ => rfl)
  have hAV (r : LargeCheapStart H) (x : PointCopy T r.val) : valency (A r) x < κ :=
    (copiedSystem_valency_le T r.val x).trans_lt (cheapCompleted_packet_lt hlt H.property _)
  obtain ⟨Z,C,a,slot,hSize,hC,hCap,hEmb,hBr⟩ :=
    singular_attach hκ hI A (fun r => r.property) hAC hAV
  let D := attach A C a slot
  have hGood (r : LargeCheapStart H) : GoodBlocks κ (A r) :=
    copied_goodBlocks T r.val (fun _ => rfl) hN
      (split_piece_profile hlt _ _ (fun b => cheap_members_lt H.val.graph hlt b (H.property b)))
  have hG : GoodBlocks κ D := goodAttached hlt A C a slot hBr hGood
  let e := GraphCode.normalIso D hSize.le
  let Y : CappedGraph κ := ⟨GraphCode.ofGraph D hSize.le,
    fun y => (valency_iso e.symm y).trans_lt (hCap (e.symm y))⟩
  have hYsize : Cardinal.mk Y.val.verts = κ := (Cardinal.mk_congr e.toEquiv).symm.trans hSize
  have hYC : Y.val.graph.Connected := hC.map e.toHom e.surjective
  have hYGood : GoodBlocks κ Y.val.graph := good_of_iso e hG
  let Y' : InternalSparseBase κ :=
    ⟨Y,hYsize,hYC,fun K hK => ⟨(hYGood K hK).size,(hYGood K hK).diameter⟩,
      internalMin_of_good hYGood⟩
  refine ⟨Y',fun r => ?_⟩
  let j := oldIn A C a slot r
  exact ⟨e.toEmbedding.comp j,fun x => ((hEmb r).2 x).trans (valency_iso e (j x))⟩

theorem allStart_read_weak_fiber {T : System V W} {G : SimpleGraph U}
    (hG : G.Connected) (h : WeakValencyEmbedding G (allStartGraph T)) :
    ∃ r : V, WeakValencyEmbedding G (copiedSystem T r).graph := by
  obtain ⟨f,hf,hv⟩ := h
  let x₀ := Classical.choice hG.nonempty
  let r := (f x₀).1
  let j := sigmaGraphIn (fun r => (copiedSystem T r).graph) r
  have h (x : U) : ∃ y : PointCopy T r, j y = f x := by
    obtain ⟨p⟩ := (hG x₀ x).map f
    have hsame : r = (f x).fst := allStart_same_fiber p
    cases he : f x with
    | mk s y =>
      rw [he] at hsame
      change r = s at hsame
      subst s
      exact ⟨y,rfl⟩
  let g (x : U) := (h x).choose
  have hg (x : U) : j (g x) = f x := (h x).choose_spec
  let F : G →g (copiedSystem T r).graph := by
    refine ⟨g,?_⟩
    intro x y he
    rw [← j.map_adj_iff,hg,hg]
    exact f.map_adj he
  refine ⟨r,F,fun _ _ he => hf ((hg _).symm.trans ((congrArg j he).trans (hg _))),?_⟩
  intro x
  have hj := sigmaGraphIn_valency (fun r => (copiedSystem T r).graph) r (g x)
  change valency _ (g x) = valency (allStartGraph T) (j (g x)) at hj
  rw [hg] at hj
  exact (hv x).trans hj.symm

theorem cheap_guest_in_large_start {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (H : CappedGraph κ) {G : SimpleGraph V} (hG : G.Connected) (hSize : Cardinal.mk V = κ)
    (hTwo : DiameterTwo (OrdinaryBlocks.system G)) (hMin : InternalMinDegree G)
    (f : cheapCode (OrdinaryBlocks.system G) ↪g H.val.graph)
    (hf : PreservesValency (cheapCode (OrdinaryBlocks.system G)) H.val.graph f) :
    ∃ r : LargeCheapStart H,
      WeakValencyEmbedding G (copiedSystem (cheapCompleted H.val.graph) r.val).graph := by
  have hp := cheapCompleted_receives_ordinary hG hTwo hMin f hf
  obtain ⟨r,g,hgj,hgv⟩ := allStart_read_weak_fiber hG hp
  let T := cheapCompleted H.val.graph
  let s (x : PointCopy T r) : Σ z, PointCopy T z := ⟨r,x⟩
  have hs : Function.Injective s := by
    intro a b h
    cases h
    rfl
  have hU : Cardinal.mk (PointCopy T r) ≤ κ :=
    (Cardinal.mk_le_of_injective hs).trans (cheapCompleted_size_budget (singular_aleph0_lt hκ) H.val.cardVertsLe H.property)
  have hL : κ ≤ Cardinal.mk (PointCopy T r) := hSize.symm.le.trans (Cardinal.mk_le_of_injective hgj)
  exact ⟨⟨r,hU.antisymm hL⟩,g,hgj,hgv⟩

/-- Takes the finite-round induced-host budget, NOT the full induced
universality budget. The resulting base embeddings can be only weak. -/
theorem sparse_internal_weak_upper_of_threeRound {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (hCover : ThreeRoundCover κ q) :
    CofinalAt (fun (G H : InternalSparseBase κ) => WeakValencyEmbedding G.val.val.graph H.val.val.graph) q := by
  classical
  obtain ⟨F,hSize,hF⟩ := hCover
  let Y (H : CappedGraph κ) : InternalSparseBase κ := (internal_host_for_cheap hκ H).choose
  refine ⟨Y '' F,Cardinal.mk_image_le.trans hSize,fun G => ?_⟩
  let S := OrdinaryBlocks.system G.val.val.graph
  have hPr := ordinary_presentation G.property.2.2.1
  have hSFree : CycleFree S.incidence := hPr.acyclic
  have hSSize : Cardinal.mk G.val.val.verts ≤ κ := G.val.val.cardVertsLe
  have hB := WitnessDecoder.mk_tags_le S hκ.aleph0_le hSSize hSFree
    (trueBlock_sup_hasNeighborhood _) (fun b => by
      obtain ⟨x,_,hx,_,_⟩ := OrdinaryBlocks.tag_two_points G.val.val.graph b
      exact ⟨x,hx⟩)
  have hCard := cheap_code_size S hκ.aleph0_le hSFree hSSize hB
  have hdeg (x : G.val.val.verts) : valency S.graph x < κ := hPr.union_eq.symm ▸ G.val.property x
  let i := GraphCode.normalIso (cheapCode S) hCard
  let cc : CappedGraph κ := ⟨GraphCode.ofGraph (cheapCode S) hCard,fun x =>
    (valency_iso i.symm x).trans_lt
      (cheap_code_strict_cap S (singular_aleph0_lt hκ) hSFree hdeg hPr.piecesSmall (i.symm x))⟩
  let coded : ThreeRoundGraph κ := ⟨cc,threeRound_iso i (cheap_code_threeRound S)⟩
  obtain ⟨H,hH,f,hf,_⟩ := hF coded
  let f0 := f.comp i.toEmbedding
  have hf0 : PreservesValency (cheapCode S) H.val.graph f0 :=
    fun x => (valency_iso i x).trans (hf (i x))
  obtain ⟨r,j,hjj,hjv⟩ := cheap_guest_in_large_start hκ H G.property.2.1 G.property.1
    hPr.metricTwo G.property.2.2.2 f0 hf0
  obtain ⟨g,hgv⟩ := (internal_host_for_cheap hκ H).choose_spec r
  exact ⟨Y H,⟨H,hH,rfl⟩,g.toHom.comp j,g.injective.comp hjj,fun x => (hjv x).trans (hgv (j x))⟩

/-- The internal induced construction in uni:val:sparse, at the unchanged
three-round joint budget (the E budget supplied by uni:val:weak-spectrum,
not the v budget for arbitrary input graphs). -/
theorem sparse_internal_subdivision_induced_upper_of_threeRound {κ q : Cardinal.{u}}
    (hκ : κ.IsSingular) (n : ℕ) (hCover : ThreeRoundCover κ q) :
    CofinalAt (fun (G H : InternalSparseBase κ) =>
      UnrootedValMode false (subdivideGraphCode hκ.aleph0_le n G.val.val)
        (subdivideGraphCode hκ.aleph0_le n H.val.val)) q := by
  refine cofinalAt_of_coding id id ?_ q (sparse_internal_weak_upper_of_threeRound hκ hCover)
  intro G H h
  obtain ⟨g,hgv⟩ := weakValency_to_subdivision hκ.aleph0_le n (G := G.val.val) (H := H.val.val) h
  exact ⟨g,hgv,fun ho => Bool.noConfusion ho⟩

#print axioms internal_host_for_cheap
#print axioms cheap_guest_in_large_start
#print axioms sparse_internal_weak_upper_of_threeRound
#print axioms sparse_internal_subdivision_induced_upper_of_threeRound

/-- The exact source condition in uni:val:weak-spectrum (3). -/
def EarlierFinite {X : Type u} (G : SimpleGraph X) : Prop :=
  ∃ r : X → X → Prop, IsWellOrder X r ∧ ∀ x, {y | G.Adj x y ∧ r y x}.Finite

theorem threeRound_earlierFinite {X : Type u} {G : SimpleGraph X} (h : ThreeRound G) :
    EarlierFinite G := by
  obtain ⟨d,hd,hF⟩ := h
  let s : Fin 3 × X → Fin 3 × X → Prop :=
    Prod.Lex (· < ·) WellOrderingRel
  let R : X → X → Prop := InvImage s (fun x => (d x,x))
  let e : R ↪r s := ⟨⟨fun x => (d x,x),fun _ _ h => congrArg Prod.snd h⟩,Iff.rfl⟩
  have hi : IsWellOrder (Fin 3 × X) s := by dsimp [s]; infer_instance
  refine ⟨R,e.isWellOrder,?_⟩
  intro x
  apply (hF x).subset
  intro y hy
  have hz : s (d y,y) (d x,x) := hy.2
  refine ⟨hy.1,?_⟩
  rcases Prod.lex_iff.mp hz with he|he
  · exact he
  · exact (hd hy.1 he.1.symm).elim

abbrev EarlierFiniteGraph (κ : Cardinal.{u}) := {G : CappedGraph κ // EarlierFinite G.val.graph}

def EarlierFiniteCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : EarlierFiniteGraph κ) (H : CappedGraph κ) => UnrootedValMode false G.val.val H.val) q

theorem earlierFiniteCover_to_threeRound {κ q : Cardinal.{u}} (h : EarlierFiniteCover κ q) :
    ThreeRoundCover κ q := by
  obtain ⟨F,hF,hCov⟩ := h
  exact ⟨F,hF,fun G => hCov ⟨G.val,threeRound_earlierFinite G.property⟩⟩

theorem sparse_internal_subdivision_induced_upper_of_earlierFinite {κ q : Cardinal.{u}}
    (hκ : κ.IsSingular) (n : ℕ) (hCover : EarlierFiniteCover κ q) :
    CofinalAt (fun (G H : InternalSparseBase κ) =>
      UnrootedValMode false (subdivideGraphCode hκ.aleph0_le n G.val.val)
        (subdivideGraphCode hκ.aleph0_le n H.val.val)) q :=
  sparse_internal_subdivision_induced_upper_of_threeRound hκ n (earlierFiniteCover_to_threeRound hCover)

/-- The two internal upper constructions with their provably distinct source
interfaces (no comparison or substitution of their input budgets). -/
theorem sparse_internal_paired_upper {κ qE qV : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ)
    (hE : EarlierFiniteCover κ qE)
    (hV : CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) qV) :
    (CofinalAt (fun (G H : InternalSparseBase κ) =>
      UnrootedValMode false (subdivideGraphCode hκ.aleph0_le n G.val.val)
        (subdivideGraphCode hκ.aleph0_le n H.val.val)) qE) ∧
    (CofinalAt (fun (G H : InternalSparseBase κ) =>
      UnrootedValMode true (subdivideGraphCode hκ.aleph0_le n G.val.val)
        (subdivideGraphCode hκ.aleph0_le n H.val.val)) qV) :=
  ⟨sparse_internal_subdivision_induced_upper_of_earlierFinite hκ n hE,
    sparse_internal_subdivision_metric_upper hκ n hV⟩

#print axioms threeRound_earlierFinite
#print axioms sparse_internal_subdivision_induced_upper_of_earlierFinite
#print axioms sparse_internal_paired_upper

end Endpoints

end IU.Root.BlockIncidence.InternalSparse.InducedMetric

