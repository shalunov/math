import MixedContinuum

/-! A single universal graph in the Boolean-valued universe from small
rosters for all proper initial histories. Choices may vary with the
generic. The embedding is a family of actual W-names on the checked
vertex roster used by §17.7.1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedNames
open Set Cardinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P V X : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem cover_finite {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) (ht : #X < ℵ₀) :
    Cover P X r := by
  classical
  have : Finite X := lt_aleph0_iff_finite.mp ht
  let E (s : Set X) (x : X) : B := if x ∈ s then ⊤ else ⊥
  refine ⟨Set X,mk_set.trans_le ((power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) ht).le.trans hr),
    E,fun F p => ?_⟩
  have dec (S : Set X) (hs : S.Finite) : ∃ q ≤ p, ∀ x ∈ S,
      condition q ≤ F x ∨ condition q ≤ (F x)ᶜ := by
    induction S,hs using Set.Finite.induction_on with
    | empty => exact ⟨p,le_rfl,fun _ h => h.elim⟩
    | @insert x S _ _ ih =>
      obtain ⟨q,hq,hq'⟩ := ih
      let D (b : Bool) := if b then F x else (F x)ᶜ
      have hf : F x ⊔ (F x)ᶜ ≤ ⨆ b, D b := sup_le (le_iSup D true) (le_iSup D false)
      rw [sup_compl_eq_top] at hf
      obtain ⟨t,ht',b,hb⟩ := condition_choose (le_top.trans hf : condition q ≤ _)
      refine ⟨t,ht'.trans hq,fun y hy => ?_⟩
      rcases mem_insert_iff.mp hy with rfl | hy
      · cases b
        · exact Or.inr hb
        · exact Or.inl hb
      exact (hq' y hy).imp (condition_mono ht' |>.trans) (condition_mono ht' |>.trans)
  obtain ⟨q,hq,h⟩ := dec univ finite_univ
  refine ⟨q,hq,{x | condition q ≤ F x},fun x t ht' => ?_⟩
  unfold E
  split
  · rename_i hx
    exact iff_of_true ((condition_mono ht').trans hx) le_top
  · rename_i hx
    have hn := (h x (mem_univ x)).resolve_left hx
    have hbot : ¬condition t ≤ (⊥ : B) := fun H => roSet_bot t ((condition_le_iff _ _).mp H)
    exact iff_of_false (fun H => hbot ((le_inf H ((condition_mono ht').trans hn)).trans_eq
      inf_compl_eq_bot)) hbot

/-- A local witness at a dense set of conditions yields an actual mixed name
with the original witness and its property recoverable densely below each p. -/
theorem mix_dense {K : Type u} (w : K → N) (R : P → K → Prop)
    (hR : ∀ p, ∃ q ≤ p, ∃ k, R q k)
    (hdown : ∀ p q, q ≤ p → ∀ k, R p k → R q k) :
    ∃ z : N, ∀ p : P, ∃ q ≤ p, ∃ k, condition q ≤ beq z (w k) ∧ R q k := by
  obtain ⟨S,hS,hd,hcov⟩ := SparseNames.exists_deciding_antichain (fun q => ∃ k, R q k) hR
  choose k hk using fun i : S => hS i.val i.property
  let a (i : S) := condition i.val
  have ha (i j : S) (h : i ≠ j) : Disjoint (a i) (a j) :=
    condition_disjoint_of_incompatible (hd i.property j.property (fun he => h (Subtype.ext he)))
  refine ⟨mix a (w ∘ k),fun p => ?_⟩
  obtain ⟨s,hs,q,hq,hqs⟩ := hcov p
  exact ⟨q,hq,k ⟨s,hs⟩,(condition_mono hqs).trans (mix_at a (w ∘ k) ha ⟨s,hs⟩),
    hdown _ _ hqs _ (hk ⟨s,hs⟩)⟩

theorem top_dense {b : B} (h : ∀ p : P, ∃ q ≤ p, condition q ≤ b) : b = ⊤ := by
  apply eq_top_of_all_roSet
  intro p
  apply (regularize_roSet _ _).1
  intro t _
  obtain ⟨q,hq,hb⟩ := h t
  exact ⟨q,hq,(condition_le_iff _ _).1 hb⟩

theorem eq_dense {a b : B}
    (h : ∀ p : P, ∃ q ≤ p, ∀ t ≤ q, (condition t ≤ a ↔ condition t ≤ b)) : a = b := by
  have aux (d e : B)
      (hle : ∀ p : P, ∃ q ≤ p, (condition q ≤ d → condition q ≤ e)) : d ≤ e := by
    intro p hp
    apply (regularize_roSet _ _).1
    intro t ht
    obtain ⟨q,hq,h⟩ := hle t
    exact ⟨q,hq,(condition_le_iff _ _).mp (h ((condition_le_iff _ _).mpr
      (d.val.lower (hq.trans ht) hp)))⟩
  apply le_antisymm
  · exact aux a b fun p => by
      obtain ⟨q,hq,he⟩ := h p
      exact ⟨q,hq,(he q le_rfl).mp⟩
  · exact aux b a fun p => by
      obtain ⟨q,hq,he⟩ := h p
      exact ⟨q,hq,(he q le_rfl).mpr⟩

theorem checked_names_apart (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {a b : V} (hne : a ≠ b) {z w : N} {c : B}
    (hz : c ≤ beq z (check (L a))) (hw : c ≤ beq w (check (L b))) :
    c ≤ (beq z w)ᶜ := by
  classical
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have h : c ⊓ beq z w ≤ beq (check (L a)) (check (L b)) := by
    rw [beq_symm z] at hz
    exact (le_inf ((le_inf (inf_le_left.trans hz) inf_le_right).trans
      (beq_trans _ _ _)) (inf_le_left.trans hw)).trans (beq_trans _ _ _)
  rwa [check_beq,ite_eq_right (fun h' => hne (hL a b h'))] at h

theorem read_checked_edge (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (H : BooleanSimpleGraph B V) {a b : V} {z w : N} {c : B}
    (hz : c ≤ beq z (check (L a))) (hw : c ≤ beq w (check (L b))) :
    c ≤ mem (pair z w) (H.readGraph L) ↔ c ≤ H.bit a b := by
  have h := pair_congr hz hw
  rw [BooleanSimpleGraph.readGraph,← ground_graphMatrix_read L hL H.bit a b]
  constructor
  · exact fun h' => (le_inf h h').trans (mem_congr_item _ _ _)
  · rw [beq_symm] at h
    exact fun h' => (le_inf h h').trans (mem_congr_item _ _ _)

section
variable [LinearOrder V] {K : V → Type u}

/-- The later vertex stores the entire adjacency row on the preceding
positions. Entries at the same position are mutually nonadjacent. -/
def historyHost (E : ∀ x : V, K x → Iio x → PosetRO P) : BooleanSimpleGraph B (Σ x, K x) where
  bit a b := if h : a.1 < b.1 then E b.1 b.2 ⟨a.1,h⟩ else
    if h : b.1 < a.1 then E a.1 a.2 ⟨b.1,h⟩ else ⊥
  symm a b := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · rw [dite_eq_left h,dite_eq_right h.not_gt,dite_eq_left h]
    · simp only [show ¬a.1 < b.1 from h.not_lt,show ¬b.1 < a.1 from h.not_gt,dite_false]
    · rw [dite_eq_right h.not_gt,dite_eq_left h,dite_eq_left h]
  loopless a := by simp

theorem history_rows (E : ∀ x : V, K x → Iio x → PosetRO P) (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (e : (Σ x, K x) ↪ V) (H : BooleanSimpleGraph B V)
    (he : ∀ a b, H.bit (e a) (e b) = (historyHost E).bit a b)
    (hE : ∀ x, ∀ (G : Iio x → B) (p : P), ∃ q ≤ p, ∃ k, ∀ y, ∀ t ≤ q,
      (condition t ≤ G y ↔ condition t ≤ E x k y))
    (F : BooleanSimpleGraph B V) (p : P) :
    ∃ Z, LocalNamedEmbedding L p F H Z := by
  classical
  let R (x : V) (q : P) (k : K x) := ∀ y : Iio x, ∀ t ≤ q,
    (condition t ≤ F.bit x y ↔ condition t ≤ E x k y)
  have HZ (x : V) := mix_dense (fun k : K x => (check (L (e ⟨x,k⟩)) : N)) (R x)
    (hE x (fun y => F.bit x y)) (fun _ _ h _ h' y _ ht => h' y _ (ht.trans h))
  choose Z hZ using HZ
  refine ⟨Z,?_,?_,?_⟩
  · intro x
    apply le_top.trans_eq
    symm
    apply top_dense
    intro t
    obtain ⟨q,hq,k,hk,_⟩ := hZ x t
    refine ⟨q,hq,?_⟩
    change condition q ≤ ⨆ a : V, ⊤ ⊓ beq (Z x) (check (L a))
    exact le_iSup_of_le (e ⟨x,k⟩) (by rw [top_inf_eq]; exact hk)
  · intro x y hxy
    apply le_top.trans_eq
    symm
    apply top_dense
    intro t
    obtain ⟨q,hq,k,hk,_⟩ := hZ x t
    obtain ⟨s,hs,l,hl,_⟩ := hZ y q
    exact ⟨s,hs.trans hq,checked_names_apart L hL
      (fun h => hxy (congrArg Sigma.fst (e.injective h)))
      ((condition_mono hs).trans hk) hl⟩
  · intro x y
    apply congrArg (condition p ⊓ ·)
    apply eq_dense
    intro t
    obtain ⟨q,hq,k,hk,hx⟩ := hZ x t
    obtain ⟨s,hs,l,hl,hy⟩ := hZ y q
    refine ⟨s,hs.trans hq,fun u hu => ?_⟩
    rw [read_checked_edge L hL H ((condition_mono (hu.trans hs)).trans hk)
      ((condition_mono hu).trans hl),he]
    change condition u ≤ F.bit x y ↔ condition u ≤
      if h : x < y then E y l ⟨x,h⟩ else if h : y < x then E x k ⟨y,h⟩ else ⊥
    rcases lt_trichotomy x y with h | rfl | h
    · rw [dite_eq_left h,F.symm]
      exact hy ⟨x,h⟩ u hu
    · rw [dite_eq_right (lt_irrefl _),dite_eq_right (lt_irrefl _),F.loopless]
    · rw [dite_eq_right h.not_gt,dite_eq_left h]
      exact hx ⟨y,h⟩ u (hu.trans hs)

theorem single_host (hV : ℵ₀ ≤ #V) (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (cov : ∀ x : V, Cover P (Iio x) #V) (p : P) :
    BelowBooleanCover L PUnit.{u+1} p := by
  classical
  choose K hk E hE using cov
  have hs : #(Σ x, K x) ≤ #V := by
    rw [mk_sigma]
    apply (sum_le_sum _ (fun _ => #V) hk).trans
    rw [sum_const',Cardinal.mul_eq_self hV]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hs
  have : Nonempty V := mk_ne_zero_iff.mp (aleph0_pos.trans_le hV).ne'
  obtain ⟨v⟩ := this
  obtain ⟨_,_,k,_⟩ := hE v (fun _ => ⊥) p
  have : Nonempty (Σ x, K x) := ⟨⟨v,k⟩⟩
  let H := (historyHost E).relabel (Function.invFun e)
  have he (a b) : H.bit (e a) (e b) = (historyHost E).bit a b := by
    simp only [H,BooleanSimpleGraph.relabel,Function.leftInverse_invFun e.injective a,
      Function.leftInverse_invFun e.injective b]
  refine ⟨fun _ => H,fun F t _ => ⟨t,le_rfl,PUnit.unit,?_⟩⟩
  exact history_rows E L hL e H he hE F t
end

theorem named_one (L : V → PSet.{u}) (p : P)
    (h : BelowBooleanCover L PUnit.{u+1} p) :
    namedLocalHostNumber L p = 1 := by
  let T := {c : Cardinal.{u} | ∃ J : Type u, #J = c ∧ BelowBooleanCover L J p}
  have ht : 1 ∈ T := ⟨PUnit.{u+1},mk_punit,h⟩
  refine le_antisymm (csInf_le' ht) (le_csInf (s := T) ⟨1,ht⟩ ?_)
  rintro c ⟨J,rfl,H,hH⟩
  let F : BooleanSimpleGraph B V := ⟨fun _ _ => ⊥,fun _ _ => rfl,fun _ => rfl⟩
  obtain ⟨_,_,j,_⟩ := hH F p le_rfl
  exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨j⟩)

theorem Cover.mono {c d : Cardinal.{u}} (h : Cover P X c) (hle : c ≤ d) :
    Cover P X d := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK.trans hle,h⟩

/-- Every infinite cardinal off the designated successors, countable
and singular cardinals included. The argument uses only upper bounds
on actual names. No conclusion of the local graph theorem is assumed. -/
theorem unrestricted_product_one {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : GroundScale κ θ) (Q : Index κ → Type u) [∀ i, Preorder (Q i)]
    (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))
    {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) (hoff : ∀ i, succ (A.ν i) ≠ r)
    (p : Full Q) : namedLocalHostNumber (ordLabel r.ord) p = 1 := by
  have hm := mk_ord_toType r
  apply named_one
  apply single_host (hr.trans_eq hm.symm) _ (ordLabel_inj r.ord)
  intro x
  have hx := (mk_Iio_lt x (by rw [hm,Ordinal.type_toType])).trans_eq hm
  rw [hm]
  rcases lt_or_ge #(Iio x) ℵ₀ with hf | hi
  · exact cover_finite hr hf
  by_cases he : ∃ j, A.ν j = #(Iio x)
  · obtain ⟨j,hj⟩ := he
    have hn : A.ν j < r := hj.trans_lt hx
    have ht := lt_of_le_of_ne (succ_le_of_lt hn) (hoff j)
    apply cover_restrict ((cover_tau hκ A Q D hdense hclosed hsize gch hcc j).mono
      (succ_le_of_lt ht))
    rw [mk_ord_toType,← hj]
    exact (lt_succ _).le
  apply cover_restrict ((cover_off hκ A Q D hdense hclosed hsize gch hcc hi
    (fun j h => he ⟨j,h⟩)).mono (succ_le_of_lt hx))
  exact (mk_ord_toType _).ge

end MixedNames
