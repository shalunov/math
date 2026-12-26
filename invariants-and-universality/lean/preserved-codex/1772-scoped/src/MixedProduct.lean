import IUPrintedSmallForcing1771

/-!
# The full sparse product, preservation in the original Boolean universe

The public regular-target result is extended to all ordinals, with an actual
cofinal name in the reverse direction.  Cofinality is tested with ≤, including
successor ordinals.  The existing strict test is recovered as well.
All graph quantifiers range over unrestricted EastonBV names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
universe u

namespace EastonBV
open Set Order Cardinal Ordinal Name

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Cofinal range in the order-theoretic sense, including a possible maximum. -/
def weakCofinalGraphTruth (A J G : Name B) : B :=
  allNameAll A fun a => allNameSome J fun i => allNameSome A fun b =>
    (mem a b ⊔ beq a b) ⊓ mem (pair i b) G

def weakCofinalityDropTruth (a : Ordinal.{u}) : B :=
  let A : Name B := check (ordPreset a)
  allNameSome (check (ordPreset a.cof.ord)) (fun J => ⨆ G : Name B,
    SetFormula.bankFunctionTruth A J G ⊓ weakCofinalGraphTruth A J G)

theorem strictDrop_le_weak (a : Ordinal.{u}) :
    (ordinalCofinalityDropTruth a : B) ≤ weakCofinalityDropTruth a :=
  iSup_mono fun _ => inf_le_inf_left _ <| iSup_mono fun _ => inf_le_inf_left _ <|
    iInf_mono fun _ => himp_le_himp le_rfl <| iSup_mono fun _ => inf_le_inf_left _ <|
      iSup_mono fun _ => inf_le_inf_left _ (inf_le_inf_right _ le_sup_left)

private theorem some_congr (A : Name B) (R : Name B → Name B → B)
    (hR : ∀ a b v, beq a b ⊓ R a v ≤ R b v) :
    ∀ a b, beq a b ⊓ allNameSome A (R a) ≤ allNameSome A (R b) := by
  intro a b
  unfold allNameSome
  rw [inf_iSup_eq]
  exact iSup_mono fun v => le_inf (inf_le_right.trans inf_le_left)
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hR a b v))

private theorem le_left_congr (z : Name B) :
    ∀ a b, beq a b ⊓ (mem a z ⊔ beq a z) ≤ mem b z ⊔ beq b z := by
  intro a b
  rw [inf_sup_left]
  exact sup_le_sup (mem_congr_item _ _ _) (by rw [beq_symm a b]; exact beq_trans _ _ _)

private theorem le_right_congr (z : Name B) :
    ∀ a b, beq a b ⊓ (mem z a ⊔ beq z a) ≤ mem z b ⊔ beq z b := by
  intro a b
  rw [inf_sup_left]
  have h : beq a b ≤ sub a b := by rw [beq_iff]; exact inf_le_left
  exact sup_le_sup (mem_congr_set h) (by rw [inf_comm]; exact beq_trans _ _ _)

theorem weakCofinalGraphTruth_checked (d a : Ordinal.{u}) (G : Name B) :
    weakCofinalGraphTruth (check (ordPreset a)) (check (ordPreset d)) G =
    ⨅ b : a.ToType, ⨆ i : d.ToType, ⨆ v : Ici b, checkedGraphRead d a G i v.val := by
  classical
  unfold weakCofinalGraphTruth
  rw [allNameAll_checkOrdinal]
  · apply iInf_congr
    intro b
    rw [allNameSome_checkOrdinal]
    · apply iSup_congr
      intro i
      rw [allNameSome_checkOrdinal]
      · apply le_antisymm
        · apply iSup_le
          intro v
          by_cases h : b ≤ v
          · exact inf_le_right.trans (le_iSup (fun w : Ici b =>
              checkedGraphRead d a G i w.val) ⟨v,h⟩)
          · rw [check_ordLabel_mem_exact,ite_eq_right (fun h' => h h'.le),
              check_beq,ite_eq_right (fun e => h (ordLabel_inj a _ _ e).le),
              sup_bot_eq,bot_inf_eq]
            exact bot_le
        · apply iSup_le
          intro v
          apply le_iSup_of_le v.val
          refine le_inf ?_ le_rfl
          rcases (show b ≤ v.val from v.property).eq_or_lt with h|h
          · apply le_sup_of_le_right
            rw [← h,beq_refl]
            exact le_top
          · apply le_sup_of_le_left
            rw [check_ordLabel_mem_exact,ite_eq_left h]
            exact le_top
      · refine predicate_inf (le_right_congr _) ?_
        intro x y
        have hi : beq x y ≤ beq (check (ordLabel d i)) (check (ordLabel d i)) := by
          rw [beq_refl]
          exact le_top
        exact (inf_le_inf_right _ (pair_congr hi le_rfl)).trans (mem_congr_item _ _ _)
    · apply some_congr
      intro i j v
      exact le_inf (inf_le_right.trans inf_le_left)
        ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (predicate_graph G v i j))
  · apply some_congr
    intro b c i
    exact some_congr (check (ordPreset a))
      (fun z v => (mem z v ⊔ beq z v) ⊓ mem (pair i v) G)
      (fun z w v => le_inf
        ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (le_left_congr v z w))
        (inf_le_right.trans inf_le_right)) b c

theorem weakCofinalGraph_domain_congr (A G : Name B) :
    ∀ x y : Name B, beq x y ⊓ weakCofinalGraphTruth A x G ≤ weakCofinalGraphTruth A y G := by
  intro x y
  apply le_iInf
  intro a
  apply le_himp_iff.2
  have h := iInf_le (fun z : Name B => mem z A ⇨
    allNameSome x (fun i => allNameSome A (fun b =>
      (mem z b ⊔ beq z b) ⊓ mem (pair i b) G))) a
  rw [inf_assoc]
  refine (inf_le_inf_left _ (le_himp_iff.1 h)).trans ?_
  unfold allNameSome
  rw [inf_iSup_eq]
  have hsub : beq x y ≤ sub x y := by rw [beq_iff]; exact inf_le_left
  exact iSup_mono fun _ => by rw [← inf_assoc]; exact inf_le_inf_right _ (mem_congr_set hsub)

theorem exists_cofinal_sequence (a : Ordinal.{u}) :
    ∃ f : a.cof.ord.ToType → a.ToType, StrictMono f ∧ IsCofinal (range f) := by
  obtain ⟨g,hg⟩ := Ordinal.exists_isFundamentalSeq (o := a) rfl
  refine ⟨fun i => Ordinal.ToType.mk (g i.toOrd),
    Ordinal.ToType.mk.strictMono.comp (hg.strictMono.comp Ordinal.ToType.mk.symm.strictMono),?_⟩
  intro b
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hg.isCofinal_range b.toOrd
  exact ⟨_,⟨Ordinal.ToType.mk i,rfl⟩,by
    simpa only [Ordinal.ToType.toOrd,OrderIso.symm_apply_apply,OrderIso.apply_symm_apply]
      using Ordinal.ToType.mk.monotone hi⟩

/-- The old cofinality still suffices, witnessed by a total, functional graph-name. -/
theorem oldCofinality_attained (a : Ordinal.{u}) :
    let A : Name B := check (ordPreset a)
    let J : Name B := check (ordPreset a.cof.ord)
    ∃ G : Name B, SetFormula.bankFunctionTruth A J G = ⊤ ∧
      totalGraphTruth A J G = ⊤ ∧ weakCofinalGraphTruth A J G = ⊤ := by
  intro A J
  obtain ⟨f,_,hf⟩ := exists_cofinal_sequence a
  let d := a.cof.ord
  let L := ordLabel d
  let W (j : d.ToType) : Name B := check (ordLabel a (f j))
  let G := namedFamilyGraph L W
  have hG (j : d.ToType) (v : Name B) :
      mem (pair (check (L j)) v) G = beq v (W j) :=
    namedFamilyGraph_read L W (ordLabel_inj d) j v
  have hread (j : d.ToType) : checkedGraphRead d a G j (f j) = ⊤ :=
    (hG j (W j)).trans (beq_refl _)
  refine ⟨G,?_,?_,?_⟩
  · apply top_unique
    apply le_iInf
    intro i
    apply le_himp_iff.2
    rw [top_inf_eq,checkedRoster_mem]
    apply iSup_le
    intro j
    apply le_iInf
    intro v
    apply le_himp_iff.2
    apply le_iInf
    intro w
    apply le_himp_iff.2
    apply le_himp_iff.2
    have h (v : Name B) : beq i (check (L j)) ⊓ mem (pair i v) G ≤ beq v (W j) :=
      (predicate_graph G v i (check (L j))).trans_eq (hG j v)
    refine (le_inf ?_ ?_).trans (beq_trans v (W j) w)
    · exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans inf_le_left)).trans (h v)
    · exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans inf_le_right)).trans ((h w).trans_eq (beq_symm _ _))
  · rw [checkedTotalGraphTruth]
    exact top_unique (le_iInf fun j => le_iSup_of_le (f j) (hread j).ge)
  · rw [weakCofinalGraphTruth_checked]
    apply top_unique
    apply le_iInf
    intro b
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hf b
    exact le_iSup_of_le i (le_iSup_of_le ⟨f i,hi⟩ (hread i).ge)

end EastonBV

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name

variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- A short weakly cofinal relation on an arbitrary ordinal projects, via
a fundamental sequence, to a short strictly cofinal relation on its regular
cofinality. The relation may be partial, and functionality need only hold on
the event being tested. -/
theorem noWeakCofinalGraph_of_regularTargets
    (hP : ∀ {ρ ψ : Cardinal.{u}}, ψ.IsRegular → ρ < ψ →
      Protects P (DeltaCount.Stage ψ) ρ)
    {a d : Ordinal.{u}} (hd : d < a.cof.ord) (G : N) :
    (SetFormula.bankFunctionTruth (check (ordPreset a)) (check (ordPreset d)) G ⊓
      weakCofinalGraphTruth (check (ordPreset a)) (check (ordPreset d)) G) = ⊥ := by
  classical
  have hsize : #d.ToType < a.cof := (mk_toType _).trans_lt (lt_ord.mp hd)
  rw [weakCofinalGraphTruth_checked]
  apply bot_unique
  by_cases hlim : IsSuccLimit a
  · have hcf := Cardinal.isRegular_cof hlim
    let _ : NoMaxOrder a.cof.ord.ToType := Cardinal.noMaxOrder hcf.aleph0_le
    obtain ⟨f,hf,hcof⟩ := exists_cofinal_sequence a
    have hex (v : a.ToType) : ∃ i, v ≤ f i := by
      obtain ⟨_,⟨i,rfl⟩,hi⟩ := hcof v
      exact ⟨i,hi⟩
    choose π hπ using hex
    let c : B := SetFormula.bankFunctionTruth (check (ordPreset a)) (check (ordPreset d)) G
    let H (j : d.ToType) (i : a.cof.ord.ToType) :=
      ⨆ v : {v // π v = i}, c ⊓ checkedGraphRead d a G j v.val
    have hD (j : d.ToType) (i k : a.cof.ord.ToType) (hik : i ≠ k) :
        Disjoint (H j i) (H j k) := by
      apply iSup_disjoint_iff.2
      intro v
      apply disjoint_iSup_iff.2
      intro w
      exact checkedGraphRead_disjoint d a G c le_rfl j v.val w.val
        (fun he => hik (v.property.symm.trans ((congrArg π he).trans w.property)))
    have hbot := (hP hcf hsize).partialMatrix le_rfl
      (Classical.choice (stage_nonempty_of_regular hcf)) H hD
    refine le_trans ?_ hbot.le
    apply le_iInf
    intro k
    obtain ⟨i,hi⟩ := exists_gt k
    refine (inf_le_inf_left c (iInf_le _ (f i))).trans ?_
    simp only [inf_iSup_eq]
    apply iSup_le
    intro j
    apply le_iSup_of_le j
    apply iSup_le
    intro v
    have hiv : i ≤ π v.val := hf.le_iff_le.mp
      ((show f i ≤ v.val from v.property).trans (hπ v.val))
    apply le_iSup_of_le ⟨π v.val,hi.trans_le hiv⟩
    exact le_iSup_of_le ⟨v.val,rfl⟩ le_rfl
  · have hle : a.cof ≤ 1 := not_lt.mp (fun h => hlim (one_lt_cof_iff.mp h))
    have hdz : d = 0 := lt_one_iff.mp <|
      hd.trans_le ((ord_le_ord.mpr hle).trans_eq Cardinal.ord_one)
    have ha : 0 < a := (bot_le.trans_lt hd).trans_le (ord_cof_le a)
    let b : a.ToType := Ordinal.ToType.mk ⟨0,ha⟩
    subst d
    exact inf_le_right.trans ((iInf_le _ b).trans (iSup_le fun i => isEmptyElim i))

theorem noWeakCofinalityDrop_of_regularTargets
    (hP : ∀ {ρ ψ : Cardinal.{u}}, ψ.IsRegular → ρ < ψ →
      Protects P (DeltaCount.Stage ψ) ρ)
    (a : Ordinal.{u}) : (weakCofinalityDropTruth a : B) = ⊥ := by
  let A : N := check (ordPreset a)
  let R (J : N) := ⨆ G : N,
    SetFormula.bankFunctionTruth A J G ⊓ weakCofinalGraphTruth A J G
  have hR : ∀ x y : N, beq x y ⊓ R x ≤ R y := by
    intro x y
    unfold R
    rw [inf_iSup_eq]
    exact iSup_mono fun G => predicate_inf (functionalGraph_domain_congr A G)
      (weakCofinalGraph_domain_congr A G) x y
  change allNameSome (check (ordPreset a.cof.ord)) R = ⊥
  rw [allNameSome_checkOrdinal _ R hR]
  exact bot_unique (iSup_le fun i => iSup_le fun G =>
    (noWeakCofinalGraph_of_regularTargets hP i.toOrd.property G).le)

private theorem simultaneous_finite_choices {V J : Type u} (U : V → J → B)
    (p : P) (h : ∀ v, p ∈ roSet (⨆ j, U v j))
    (s : Set V) (hs : s.Finite) :
    ∃ q ≤ p, ∀ v ∈ s, ∃ j, q ∈ roSet (U v j) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨p,le_rfl,fun _ h => False.elim h⟩
  | @insert a s _ _ ih =>
    obtain ⟨q,hq,hqs⟩ := ih
    obtain ⟨r,hr,j,hj⟩ := (roSet_iSup _ _).1 (h a) q hq
    refine ⟨r,hr.trans hq,?_⟩
    intro v hv
    rcases mem_insert_iff.mp hv with rfl | hv
    · exact ⟨j,hj⟩
    · obtain ⟨i,hi⟩ := hqs v hv
      exact ⟨i,(U v i : LowerSet P).lower hr hi⟩

/-- No partial function from a smaller ordinal can cover a checked finite
cardinal. A single condition decides preimages for the whole finite range. -/
theorem noFiniteCardinalCollapse {d : Ordinal.{u}} {κ : Cardinal.{u}}
    (hκ : κ < ℵ₀) (hd : d < κ.ord) (G : N) :
    (SetFormula.bankFunctionTruth (check (ordPreset κ.ord)) (check (ordPreset d)) G ⊓
      SetFormula.bankCoverageTruth (check (ordPreset κ.ord)) (check (ordPreset d)) G) = ⊥ := by
  classical
  let c : B := SetFormula.bankFunctionTruth (check (ordPreset κ.ord)) (check (ordPreset d)) G
  apply bot_unique
  intro p hp
  obtain ⟨hfun,hcov⟩ := (roSet_inf _ _ _).1 hp
  let U (v : κ.ord.ToType) (i : d.ToType) := checkedGraphRead d κ.ord G i v
  have h (v : κ.ord.ToType) : p ∈ roSet (⨆ i, U v i) := by
    let z : N := check (ordLabel κ.ord v)
    have h₀ := iInf_le (fun w : N => mem w (check (ordPreset κ.ord)) ⇨
      ⨆ i : N, mem i (check (ordPreset d)) ⊓ mem (pair i w) G) z
    rw [show mem z (check (ordPreset κ.ord)) = ⊤ from checkedRoster_mem_at _ v,top_himp] at h₀
    change _ ≤ allNameSome (check (ordPreset d)) (fun i => mem (pair i z) G) at h₀
    rw [allNameSome_checkOrdinal _ _ (predicate_graph G z)] at h₀
    exact h₀ hcov
  let _ : Finite κ.ord.ToType := mk_lt_aleph0_iff.mp ((mk_ord_toType _).trans_lt hκ)
  obtain ⟨q,hq,hs⟩ := simultaneous_finite_choices U p h univ finite_univ
  choose g hg using fun v => hs v (mem_univ v)
  have hc : q ∈ roSet c := (c : LowerSet P).lower hq hfun
  have hinj : Function.Injective g := by
    intro x y he
    by_contra hne
    have hD := checkedGraphRead_disjoint d κ.ord G c le_rfl (g x) x y hne
    have hx : q ∈ roSet (c ⊓ checkedGraphRead d κ.ord G (g x) x) :=
      (roSet_inf _ _ _).2 ⟨hc,hg x⟩
    have hy : q ∈ roSet (c ⊓ checkedGraphRead d κ.ord G (g x) y) :=
      (roSet_inf _ _ _).2 ⟨hc,by rw [he]; exact hg y⟩
    have hb := (roSet_inf _ _ _).2 ⟨hx,hy⟩
    rw [disjoint_iff.mp hD] at hb
    exact roSet_bot q hb
  have hlt : #d.ToType < #κ.ord.ToType :=
    ((mk_toType _).trans_lt (lt_ord.mp hd)).trans_eq (mk_ord_toType _).symm
  exact (hlt.not_ge (mk_le_of_injective hinj)).elim

theorem noCardinalCollapse_of_regularTargets
    (hP : ∀ {ρ ψ : Cardinal.{u}}, ψ.IsRegular → ρ < ψ →
      Protects P (DeltaCount.Stage ψ) ρ)
    (κ : Cardinal.{u}) : (cardinalCollapseTruth κ : B) = ⊥ := by
  let A : N := check (ordPreset κ.ord)
  let R (J : N) := ⨆ G : N,
    SetFormula.bankFunctionTruth A J G ⊓ SetFormula.bankCoverageTruth A J G
  have hR : ∀ x y : N, beq x y ⊓ R x ≤ R y := by
    intro x y
    unfold R
    rw [inf_iSup_eq]
    exact iSup_mono fun G => predicate_inf (functionalGraph_domain_congr A G)
      (coversGraph_domain_congr A G) x y
  change allNameSome A R = ⊥
  rw [allNameSome_checkOrdinal _ R hR]
  apply bot_unique
  apply iSup_le
  intro i
  apply iSup_le
  intro G
  rcases lt_or_ge κ ℵ₀ with hκ | hκ
  · exact (noFiniteCardinalCollapse hκ i.toOrd.property G).le
  · exact (noInfiniteCardinalCollapse_of_regularCofinalGraph hP hκ i.toOrd.property G).le

/-- Full preservation, in the original product's regular opens, assuming only
the listed local block properties. No chosen generic or ground-only
enumeration of all names is involved. -/
theorem groundScale_preserves_strong_of_middle {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (hMiddle : ∀ i, Protects (Q i) (DeltaCount.Stage (succ (A.ν i))) (A.ν i)) :
    let R := PosetRO ((i : SparseSpectrum.Index κ) → Q i)
    (∀ c : Cardinal.{u}, (cardinalCollapseTruth c : R) = ⊥) ∧
    (∀ a : Ordinal.{u}, (weakCofinalityDropTruth a : R) = ⊥) ∧
    (∀ a : Ordinal.{u}, (ordinalCofinalityDropTruth a : R) = ⊥) ∧
    (∀ a : Ordinal.{u},
      let U : Name R := check (ordPreset a)
      let J : Name R := check (ordPreset a.cof.ord)
      ∃ G : Name R, SetFormula.bankFunctionTruth U J G = ⊤ ∧
        totalGraphTruth U J G = ⊤ ∧ weakCofinalGraphTruth U J G = ⊤) := by
  have hprot : ∀ {ρ ψ : Cardinal.{u}}, ψ.IsRegular → ρ < ψ →
      Protects ((i : SparseSpectrum.Index κ) → Q i) (DeltaCount.Stage ψ) ρ :=
    fun {_ _} => groundScale_allSource_protects_of_middle hκ A Q D hdense hclosed hsize
      hcc gch hMiddle
  exact ⟨noCardinalCollapse_of_regularTargets hprot,
    noWeakCofinalityDrop_of_regularTargets hprot,
    fun a => bot_unique ((strictDrop_le_weak a).trans
      (noWeakCofinalityDrop_of_regularTargets hprot a).le),oldCofinality_attained⟩

theorem groundScale_preserves_of_middle {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (hMiddle : ∀ i, Protects (Q i) (DeltaCount.Stage (succ (A.ν i))) (A.ν i)) :
    (∀ c : Cardinal.{u}, (cardinalCollapseTruth c :
      PosetRO ((i : SparseSpectrum.Index κ) → Q i)) = ⊥) ∧
    (∀ a : Ordinal.{u}, (ordinalCofinalityDropTruth a :
      PosetRO ((i : SparseSpectrum.Index κ) → Q i)) = ⊥) := by
  have h := groundScale_preserves_strong_of_middle hκ A Q D hdense hclosed hsize hcc gch hMiddle
  exact ⟨h.1,h.2.2.1⟩

end EastonGround
end
