import IUActualSharpLevels

/-! The limit-length heights themselves form the indiscernible class.
The first generator after a limit has exactly the ordinals of the earlier hull
as predecessors. The finite compression below moves that generator too. -/

noncomputable section
namespace IU.CardinalFoundation.Silver

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside CutTemplate
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}} {I : Type} {m n : ℕ}

theorem support_move {L : Language.{u,u}} {P : Type u} {b : Ordinal.{u}}
    (d : b.ToType → b.ToType) (t : Terms L P b) :
    (t.relabel (Sum.map d id)).varFinsetLeft = t.varFinsetLeft.image d := by
  induction t with
  | var i => cases i <;> simp
  | func _ _ ih => simp [ih, Finset.biUnion_image]

variable {A : ZFSet.{u}} {γ a b : Ordinal.{u}}
  [skolemLanguage.{u}.Structure ↥(levels A κ.ord)]
  (B : Bank skolemLanguage (levels A κ.ord) (γ+1).ToType)
  (S : SourceExpansion skolemLanguage (levels A κ.ord) A levels)
  (U : B.Unary A) (laws : HullConclusions S B U)

include laws

theorem boundary_image (ha : Order.IsSuccLimit a) (h : a ≤ b) (k : b.ToType)
    (hk : (k : Ordinal) = a) (q : B.Model b) (hq : B.Mem b q (B.generator k)) :
    ∃ p, B.modelMap (Bank.inc h) p = q := by
  classical
  revert hq
  refine Quotient.inductionOn q ?_
  intro t ht
  let s := insert k t.varFinsetLeft
  let e := Bank.inc h
  have sm (j) (hj : j ∈ t.varFinsetLeft) : j ∈ s := Finset.mem_insert_of_mem hj
  have sk : k ∈ s := Finset.mem_insert_self _ _
  have pre := s.finite_toSet.preimage e.injective.injOn
  obtain ⟨i,hi⟩ := Bank.finite_upper_bound ha pre.toFinset
  have early (j) (hj : j ∈ s) (lt : j < k) : j < e i := by
    have lt' : (j : Ordinal) < a := hk ▸ (show (j : Ordinal) < (k : Ordinal) from
      (@Ordinal.ToType.mk b).symm.strictMono lt)
    let p : a.ToType := Ordinal.ToType.mk ⟨j,lt'⟩
    have eq : e p = j := by
      apply (@Ordinal.ToType.mk b).symm.injective
      apply Subtype.ext
      change (Bank.inc h p : Ordinal) = (j : Ordinal)
      rw [Bank.inc_toOrd]
      simp only [p,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
    rw [← eq]
    exact e.strictMono (hi p (pre.mem_toFinset.mpr (show e p ∈ s by rwa [eq])))
  obtain ⟨r,hr,he,_⟩ := Bank.finite_compression ha h i s
  let d := e ∘ r
  have mono : StrictMonoOn d ↑s := fun _ hx _ hy hxy => e.strictMono (hr hx hy hxy)
  have dk : d k < k := by
    apply (@Ordinal.ToType.mk b).symm.lt_iff_lt.mp
    change (Bank.inc h (r k) : Ordinal) < (k : Ordinal)
    rw [Bank.inc_toOrd,hk]
    exact (r k).toOrd.prop
  let w : Terms skolemLanguage (γ+1).ToType b := .var (.inl k)
  let u := t.relabel (Sum.map d id)
  let z : Terms skolemLanguage (γ+1).ToType b := .var (.inl (d k))
  obtain ⟨f,hf,H⟩ := B.simultaneous ![t,w,u,z]
  let R := ⋃ j : Fin 4, ((![t,w,u,z] j).varFinsetLeft : Set b.ToType)
  have st {j} (hj : j ∈ t.varFinsetLeft) : j ∈ R := Set.mem_iUnion.mpr ⟨0,hj⟩
  have dd : d k ∈ R := Set.mem_iUnion.mpr ⟨3,show d k ∈ z.varFinsetLeft by simp [z]⟩
  have sd {j} (hj : j ∈ t.varFinsetLeft) : d j ∈ R := by
    refine Set.mem_iUnion.mpr ⟨2, show d j ∈ u.varFinsetLeft from ?_⟩
    unfold u
    rw [support_move]
    exact Finset.mem_image_of_mem d hj
  have dg : StrictMonoOn (f ∘ d) ↑s := by
    have sub {j} (hj : j ∈ s) : d j ∈ R := by
      rcases Finset.mem_insert.mp hj with rfl | hz
      · exact dd
      exact sd hz
    exact fun _ hx _ hy hxy => hf (sub hx) (sub hy) (mono hx hy hxy)
  have sub : t.varFinsetLeft ∪ w.varFinsetLeft ⊆ s := by simp [s,w,Finset.union_comm]
  have low : (B.eval (f ∘ d) t).val ∈ (B.point (f (d k))).val :=
    (B.independent t w (Bank.pairPlacement t w) (f ∘ d) (place_strict _ _)
      (fun _ hx _ hy hxy => dg (sub hx) (sub hy) hxy)).2.mp ht
  have eq := Bank.remarkable laws.1.increasing laws.1.tail t k (f (d k)) (f ∘ d) f
    (fun _ hx _ hy hxy => dg (sm _ hx) (sm _ hy) hxy)
    (fun _ hx _ hy hxy => hf (st hx) (st hy) hxy)
    (fun j hj hjk => ⟨congrArg f (he _ (sm j hj) (early j (sm j hj) hjk)),
      dg (sm j hj) sk hjk⟩)
    (fun j hj hkj => ⟨dg.monotoneOn sk (sm j hj) hkj,
      hf.monotoneOn dd (st hj) (dk.le.trans hkj)⟩) low
  have eq' : B.eval f u = B.eval f t := by
    unfold u Bank.eval
    rw [Term.realize_relabel,Sum.elim_comp_map]
    exact eq
  refine ⟨Quotient.mk _ (t.relabel (Sum.map r id)),?_⟩
  rw [B.modelMap_mk,Term.relabel_relabel,Sum.map_comp_map]
  exact (B.eq_iff u t).mpr ((H 2 0).1.mpr eq')

theorem exact_hull (a : Ordinal.{u}) : B.hull a = levels A (B.hull a).rank := by
  have eq := laws.2.2.2.1 a
  exact eq.trans (congrArg (levels A) ((congrArg ZFSet.rank eq).trans (observed.rank_eq A _)).symm)

theorem fixes (ha : Order.IsSuccLimit a) (h : a ≤ b) (p : B.Model a) :
    B.collapse (B.modelMap (Bank.inc h) p) = B.collapse p := by
  have e := laws.2.2.2.2.2.2.2.1 a b ha h (B.collapseIso S.sep_ok a p)
  rw [B.hullMap_collapseIso] at e
  exact e

theorem height_point (ha : Order.IsSuccLimit a) (k : b.ToType) (hk : (k : Ordinal) = a) :
    B.collapse (B.generator k) = (B.hull a).rank.toZFSet := by
  have h : a ≤ b := hk ▸ k.toOrd.property.le
  have ord := B.collapse_generator_isOrdinal laws.1.ord k
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have hz' := ord.mem hz
    obtain ⟨q,hq,rfl⟩ := (B.mem_collapse _ _).mp hz
    obtain ⟨p,rfl⟩ := boundary_image B S U laws ha h k hk q hq
    rw [fixes B S U laws ha h p] at hz' ⊢
    have lt := ZFSet.rank_lt_of_mem (B.collapseIso S.sep_ok a p).prop
    exact hz'.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (show (B.collapse p).rank < (B.hull a).rank from lt)
  · intro hz
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    have hm : j.toZFSet ∈ B.hull a := by
      rw [exact_hull B S U laws a]
      exact (observed.toZFSet_mem_iff A).mpr hj
    obtain ⟨p,hp⟩ := (B.collapseIso S.sep_ok a).surjective ⟨_,hm⟩
    have ep : B.collapse p = j.toZFSet := congrArg Subtype.val hp
    obtain ⟨i,hi⟩ := Bank.ordinal_below_generator laws.1.increasing laws.1.ord observed
      laws.1.cuts U S.sep_ok S.witness (observed.transitive _ _) ha p
      (by rw [ep];exact ZFSet.isOrdinal_toZFSet _)
    have ik : Bank.inc h i < k := by
      apply (@Ordinal.ToType.mk b).symm.lt_iff_lt.mp
      change (Bank.inc h i : Ordinal) < (k : Ordinal)
      rw [Bank.inc_toOrd,hk]
      exact i.toOrd.prop
    have mem := (B.collapse_mem_iff S.sep_ok _ _).mpr ((B.modelMap_mem_iff (Bank.inc h) _ _).mpr hi)
    rw [B.modelMap_generator,fixes B S U laws ha h p,ep] at mem
    exact ord.mem_trans mem (B.collapse_generator_mem laws.1.increasing ik)

theorem height_lt (ha : Order.IsSuccLimit a) (hb : Order.IsSuccLimit b) (h : a < b) :
    (B.hull a).rank < (B.hull b).rank := by
  let i : (b+1).ToType := Ordinal.ToType.mk ⟨a,h.trans (lt_add_one b)⟩
  let j : (b+1).ToType := Ordinal.ToType.mk ⟨b,lt_add_one b⟩
  have lt : i < j := Ordinal.ToType.mk.strictMono h
  have r := B.collapse_generator_mem laws.1.increasing lt
  rw [height_point B S U laws ha i (by simp [i,Ordinal.ToType.toOrd]),
    height_point B S U laws hb j (by simp [j,Ordinal.ToType.toOrd])] at r
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp r

theorem generator_read (ha : Order.IsSuccLimit a) (h : a < b) :
    ∃ i : b.ToType, (i : Ordinal) = a ∧ B.collapse (B.generator i) = (B.hull a).rank.toZFSet :=
  let i : b.ToType := Ordinal.ToType.mk ⟨a,h⟩
  have e : (i : Ordinal) = a := by simp [i,Ordinal.ToType.toOrd]
  ⟨i,e,height_point B S U laws ha i e⟩

theorem move_terms (b : Ordinal.{u}) (t : Fin n → Terms skolemLanguage (γ+1).ToType b)
    (d : b.ToType → b.ToType)
    (hd : ∀ i j, ∀ p ∈ (t i).varFinsetLeft, ∀ q ∈ (t j).varFinsetLeft, p < q → d p < d q)
    (φ : language.Formula (Fin n)) :
    letI := structureOn A (B.hull b)
    φ.Realize (B.atHull ∘ t) ↔
      φ.Realize (fun i => B.atHull ((t i).relabel (Sum.map d id))) := by
  let R := Finset.univ.biUnion fun i => (t i).varFinsetLeft
  let r := fun i => (t i).relabel (Sum.map d id)
  have sub (i) : (t i).varFinsetLeft ⊆ R :=
    Finset.subset_biUnion_of_mem (fun i => (t i).varFinsetLeft) (Finset.mem_univ i)
  have sub' (i) : (r i).varFinsetLeft ⊆ R.image d := by
    unfold r
    rw [support_move]
    exact Finset.image_mono d (sub i)
  let f : b.ToType → Index.{u} := place _ (R.image d).countable_toSet
  have hf : StrictMonoOn f ↑(R.image d) := place_strict _ _
  have he : StrictMonoOn (f ∘ d) ↑R := by
    intro p hp q hq hpq
    apply hf (Finset.mem_image_of_mem d hp) (Finset.mem_image_of_mem d hq)
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hq
    exact hd i j p hi q hj hpq
  have val : B.eval f ∘ r = B.eval (f ∘ d) ∘ t := by
    funext i
    simp only [Function.comp_apply,r,Bank.eval,Term.realize_relabel,Sum.elim_comp_map]
    rfl
  have e := Bank.transfer_formula U S.sep_ok S.witness φ r sub' f hf
  have l := Bank.transfer_formula U S.sep_ok S.witness φ t sub (f ∘ d) he
  rw [val,laws.2.1] at e
  rw [laws.2.1] at l
  exact l.trans e.symm

def Heights (x : ZFSet.{u}) : Prop :=
  ∃ j : LimitIndex κ, x = (B.hull j.val.val).rank.toZFSet

def Align (C : ZFSet.{u} → Prop) (D : ZFSet.{u}) (v w : Fin n → ZFSet.{u}) : Prop :=
  (∀ j, (v j ∈ D ∧ w j = v j) ∨ (v j ∉ D ∧ w j ∉ D ∧ C (v j) ∧ C (w j))) ∧
  ∀ i j, v i ∉ D → v j ∉ D → (v i ∈ v j ↔ w i ∈ w j)

theorem represent {x : ZFSet.{u}} (ha : Order.IsSuccLimit a) (hb : Order.IsSuccLimit b)
    (h : Heights B x) (lo : x ∉ B.hull a) (hi : x ∈ B.hull b) :
    ∃ i : b.ToType, a ≤ (i : Ordinal) ∧ B.collapse (B.generator i) = x := by
  obtain ⟨j,rfl⟩ := h
  rw [exact_hull B S U laws a,observed.toZFSet_mem_iff] at lo
  rw [exact_hull B S U laws b,observed.toZFSet_mem_iff] at hi
  have aj : a ≤ j.val.val := le_of_not_gt fun e => lo (height_lt B S U laws j.prop ha e)
  have jb : j.val.val < b := by
    rcases lt_trichotomy j.val.val b with e|e|e
    · exact e
    · rw [e] at hi
      exact (lt_irrefl _ hi).elim
    · exact (hi.asymm (height_lt B S U laws hb j.prop e)).elim
  obtain ⟨i,r,s⟩ := generator_read B S U laws j.prop jb
  exact ⟨i,r.symm ▸ aj,s⟩

omit laws in
theorem extend_partial {J : Type u} [LinearOrder J] (R : J → J → Prop)
    (ho : ∀ i j k l, R i j → R k l → (i < k ↔ j < l)) :
    ∃ d : J → J, (∀ i j, R i j → d i = j) ∧
      ∀ i j, (∃ k, R i k) → (∃ k, R j k) → i < j → d i < d j := by
  classical
  let d (i) := if h : ∃ j, R i j then h.choose else i
  have spec (i) (h : ∃ j, R i j) : R i (d i) := by
    rw [show d i = h.choose from dite_eq_left h]
    exact h.choose_spec
  refine ⟨d,?_,fun i j hi hj => (ho _ _ _ _ (spec i hi) (spec j hj)).mp⟩
  intro i j r
  have s := spec i ⟨j,r⟩
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl i ((ho _ _ _ _ r s).mpr h))
    (le_of_not_gt fun h => lt_irrefl i ((ho _ _ _ _ s r).mpr h))

theorem generator_order (i j : b.ToType) :
    i < j ↔ B.collapse (B.generator i) ∈ B.collapse (B.generator j) := by
  refine ⟨B.collapse_generator_mem laws.1.increasing,fun h => ?_⟩
  rcases lt_trichotomy i j with lt|e|gt
  · exact lt
  · subst i
    exact (lt_irrefl _ (ZFSet.rank_lt_of_mem h)).elim
  exact ((ZFSet.rank_lt_of_mem h).asymm
    (ZFSet.rank_lt_of_mem (B.collapse_generator_mem laws.1.increasing gt))).elim

theorem local_tail (ha : Order.IsSuccLimit a) (hb : Order.IsSuccLimit b) (h : a ≤ b)
    (v w : Fin n → ↥(B.hull b))
    (match' : Align (Heights B) (B.hull a) (Subtype.val ∘ v) (Subtype.val ∘ w))
    (φ : language.Formula (Fin n)) :
    letI := structureOn A (B.hull b)
    φ.Realize v ↔ φ.Realize w := by
  let R (i j : b.ToType) := ((i : Ordinal) < a ∧ i = j) ∨
    (a ≤ (i : Ordinal) ∧ a ≤ (j : Ordinal) ∧ ∃ l, (v l).val ∉ B.hull a ∧
      B.collapse (B.generator i) = (v l).val ∧ B.collapse (B.generator j) = (w l).val)
  have cmp (i j : b.ToType) : i < j ↔ (i : Ordinal) < (j : Ordinal) :=
    (@Ordinal.ToType.mk b).symm.lt_iff_lt.symm
  have ho : ∀ i j k l, R i j → R k l → (i < k ↔ j < l) := by
    rintro i j k l (⟨hi,rfl⟩|⟨hi,hj,p,hp,eqi,eqj⟩) (⟨hk,rfl⟩|⟨hk,hl,q,hq,eqk,eql⟩)
    · rfl
    · exact iff_of_true ((cmp _ _).mpr (hi.trans_le hk)) ((cmp _ _).mpr (hi.trans_le hl))
    · exact iff_of_false (not_lt_of_ge ((cmp _ _).mpr (hk.trans_le hi)).le)
        (not_lt_of_ge ((cmp _ _).mpr (hk.trans_le hj)).le)
    · rw [generator_order B S U laws,generator_order B S U laws,eqi,eqj,eqk,eql]
      exact match'.2 p q hp hq
  obtain ⟨d,hd,inc⟩ := extend_partial R ho
  have old (i : a.ToType) : R (Bank.inc h i) (Bank.inc h i) :=
    Or.inl ⟨by rw [Bank.inc_toOrd];exact i.toOrd.prop,rfl⟩
  have fix : d ∘ Bank.inc h = Bank.inc h := funext fun i => hd _ _ (old i)
  have slot (j : Fin n) : ∃ t : Terms skolemLanguage (γ+1).ToType b,
      B.atHull t = v j ∧ B.atHull (t.relabel (Sum.map d id)) = w j ∧
      ∀ i ∈ t.varFinsetLeft, ∃ k, R i k := by
    rcases match'.1 j with ⟨hv,hw⟩|⟨hv,hw,hv',hw'⟩
    · obtain ⟨t,ht⟩ := B.atHull_surjective a ⟨(v j).val,hv⟩
      have eq : B.atHull (t.relabel (Sum.map (Bank.inc h) id)) = v j := by
        apply Subtype.ext
        exact (fixes B S U laws ha h (Quotient.mk _ t)).trans (congrArg Subtype.val ht)
      refine ⟨_,eq,?_,?_⟩
      · rw [Term.relabel_relabel,Sum.map_comp_map,fix]
        exact eq.trans (Subtype.ext hw.symm)
      · rw [Bank.support_relabel]
        intro i hi
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
        exact ⟨_,old p⟩
    · obtain ⟨i,hi,ei⟩ := represent B S U laws ha hb hv' hv (v j).prop
      obtain ⟨k,hk,ek⟩ := represent B S U laws ha hb hw' hw (w j).prop
      have r : R i k := Or.inr ⟨hi,hk,j,hv,ei,ek⟩
      refine ⟨.var (.inl i),Subtype.ext ei,?_,?_⟩
      · change B.atHull (.var (.inl (d i))) = _
        rw [hd _ _ r]
        exact Subtype.ext ek
      · simpa using (show ∃ k, R i k from ⟨_,r⟩)
  choose t ht hw hs using slot
  have cmp' := move_terms B S U laws b t d
    (fun i j p hp q hq => inc p q (hs i p hp) (hs j q hq)) φ
  rw [show B.atHull ∘ t = v from funext ht,show
    (fun j => B.atHull ((t j).relabel (Sum.map d id))) = w from funext hw] at cmp'
  exact cmp'

end IU.CardinalFoundation.Silver
