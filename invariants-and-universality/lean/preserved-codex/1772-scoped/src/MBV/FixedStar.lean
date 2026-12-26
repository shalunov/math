import MBV.FixedFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2400000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ
local notation "I" => Index ρ

/-- List the support on a strengthening, with its own short ground enumeration.
The support before the decision can have size ρ. -/
private theorem capStar (l : Levels ρ) (X : BooleanSimpleGraph B V)
    (h : ∀ x (p : P), ∃ q ≤ p, #{y | condition q ⊓ X.bit x y ≠ ⊥} < ρ) :
    Capped l X := by
  classical
  apply (capped_iff l X).2
  intro x p
  obtain ⟨q,hq,hs⟩ := h x p
  let S := {y | condition q ⊓ X.bit x y ≠ ⊥}
  obtain ⟨e⟩ := (Cardinal.eq (α := DeltaCount.Stage #S) (β := S)).mp (mk_ord_toType _)
  let f (i : DeltaCount.Stage #S) (y : V) : B := if (e i).val = y then ⊤ else ⊥
  refine ⟨q,hq,#S,hs,f,?_,?_⟩
  · intro i y z ne
    rcases eq_or_ne (e i).val y with he|he
    · have hn := he.trans_ne ne
      simp [f,hn]
    · simp [f,he]
  · intro y
    by_cases hy : condition q ⊓ X.bit x y = ⊥
    · exact hy.le.trans bot_le
    apply le_iSup_of_le (e.symm ⟨y,hy⟩)
    simp [f]

/-- The root carries the fixed cofinal list and a second list chosen by a.
Each palette alternative gets its own private leaves, with the incidence
bit of that choice. On the complementary piece its leaves attach instead
to fixed arms, using at most one extra leaf per original fixed slot. -/
theorem fixed_star (hr : ρ.IsSingular) (l : Levels ρ) (b : V → Cardinal.{u})
    (hi : ∀ k, ℵ₀ ≤ b k) (ht : ∀ k, b k < ρ) (a : DegreeChoices P ρ) :
    ∃ X : BooleanSimpleGraph B V, Capped l X ∧ Nonempty (StarRead b a X) := by
  classical
  let A := GroundScale.of_singular hr hr.pos
  let Arms := I ⊕ I
  let Fixed := Σ i : I, DeltaCount.Stage (A.ν i)
  let Palette := Σ k : V, DeltaCount.Stage (b k)
  let Leaves := Fixed ⊕ (I × Palette)
  let D := Arms ⊕ Option Leaves
  have hω : ℵ₀ ≤ ρ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hr.aleph0_le))
  have hI : #I ≤ ρ := (mk_ord_toType _).trans_le hr.cof_ord_lt.le
  have hA : #Arms = ρ.ord.cof := by
    unfold Arms
    rw [mk_sum,Cardinal.lift_id,show #I = ρ.ord.cof from mk_ord_toType _,add_eq_self hω]
  have product {s t : Cardinal.{u}} (hs : s ≤ ρ) (ht' : t ≤ ρ) : s * t ≤ ρ :=
    (mul_le_mul' hs ht').trans_eq ((mul_eq_max hr.aleph0_le hr.aleph0_le).trans (max_self ρ))
  have hF : #Fixed ≤ ρ := by
    unfold Fixed
    rw [mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans (product hI
      (ciSup_le' fun i => (mk_ord_toType _).trans_le (A.below i).le))
  have hK : #Palette ≤ ρ := by
    unfold Palette
    rw [mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans (product (mk_ord_toType _).le
      (ciSup_le' fun k => (mk_ord_toType _).trans_le (ht k).le))
  have hρF : ρ ≤ #Fixed := by
    apply le_of_not_gt
    intro h
    obtain ⟨i,hν⟩ := A.cofinal _ h
    let f (x : DeltaCount.Stage (A.ν i)) : Fixed := ⟨i,x⟩
    have inj : Function.Injective f := fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
    exact hν.not_ge ((mk_ord_toType _).symm.trans_le (mk_le_of_injective inj))
  have hVar : #(I × Palette) ≤ ρ := by
    simp only [mk_prod,Cardinal.lift_id]
    exact product hI hK
  obtain ⟨slot⟩ := (Cardinal.le_def (I × Palette) Fixed).mp (hVar.trans hρF)
  have hL : #Leaves ≤ ρ := by
    unfold Leaves
    simp only [mk_sum,Cardinal.lift_id]
    exact Cardinal.add_le_of_le hr.aleph0_le hF hVar
  have hD : #D = ρ := by
    apply le_antisymm
    · unfold D
      simp only [mk_sum,Cardinal.lift_id,mk_option]
      exact Cardinal.add_le_of_le hr.aleph0_le (hA.trans_le hr.cof_ord_lt.le)
        (Cardinal.add_le_of_le hr.aleph0_le hL (one_le_aleph0.trans hr.aleph0_le))
    · let f (x : Fixed) : D := .inr (some (.inl x))
      have inj : Function.Injective f :=
        fun _ _ he => Sum.inl.inj (Option.some.inj (Sum.inr.inj he))
      exact hρF.trans (mk_le_of_injective inj)
  obtain ⟨e⟩ := (Cardinal.eq (α := D) (β := V)).mp (hD.trans (mk_ord_toType _).symm)
  let F : Arms → Option Leaves → B
    | _, none => ⊤
    | .inl i, some (.inl ⟨j,_⟩) => if i = j then ⊤ else ⊥
    | .inl i, some (.inr z) => if i = (slot z).1 then (a.pick z.1 z.2.1)ᶜ else ⊥
    | .inr i, some (.inr (j,⟨k,_⟩)) => if i = j then a.pick i k else ⊥
    | _, _ => ⊥
  /- Every private leaf has a parent on all of truth. For variable slots the
  two possible arms have complementary incidence bits. -/
  have _leafCover (z : Leaves) : (⨆ t, F t (some z)) = ⊤ := by
    apply top_unique
    rcases z with ⟨i,x⟩ | ⟨i,k,x⟩
    · exact le_iSup_of_le (.inl i) (by simp [F])
    · apply (show a.pick i k ⊔ (a.pick i k)ᶜ = ⊤ from sup_compl_eq_top).ge.trans
      exact sup_le (le_iSup_of_le (.inr i) (by simp [F]))
        (le_iSup_of_le (.inl (slot (i,⟨k,x⟩)).1) (by simp [F]))
  have _leafPrivate (z : Leaves) (t u : Arms) (ne : t ≠ u) :
      Disjoint (F t (some z)) (F u (some z)) := by
    rcases z with ⟨i,x⟩ | ⟨i,k,x⟩
    · rcases t with j|j <;> rcases u with m|m <;> simp [F]
      split_ifs with h h' <;> try exact disjoint_bot_left
      all_goals try exact disjoint_bot_right
      exact (ne (congrArg Sum.inl (h.trans h'.symm))).elim
    · rcases t with j|j <;> rcases u with m|m <;>
        simp only [F] <;> split_ifs with h h' <;> try exact disjoint_bot_left
      all_goals try exact disjoint_bot_right
      · exact (ne (congrArg Sum.inl (h.trans h'.symm))).elim
      · subst m
        exact le_compl_iff_disjoint_right.mp le_rfl
      · subst j
        exact (le_compl_iff_disjoint_right.mp le_rfl).symm
      · exact (ne (congrArg Sum.inr (h.trans h'.symm))).elim
  let E : D → D → B
    | .inl t, .inr z => F t z
    | .inr z, .inl t => F t z
    | _, _ => ⊥
  let T : BooleanSimpleGraph B D :=
    ⟨E,fun x y => by cases x <;> cases y <;> rfl,fun x => by cases x <;> rfl⟩
  let X := T.relabel e.symm
  have read (x y : D) : X.bit (e x) (e y) = E x y := by
    change E (e.symm (e x)) (e.symm (e y)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  let root := e (.inr none)
  let arm (t : Arms) := e (.inl t)
  have rightBound (z : Option Leaves) : #{y | X.bit (e (.inr z)) y ≠ ⊥} ≤ ρ.ord.cof := by
    have sub : {y | X.bit (e (.inr z)) y ≠ ⊥} ⊆ range arm := by
      intro y hy
      obtain ⟨(t|w),rfl⟩ := e.surjective y
      · exact ⟨t,rfl⟩
      · exact (hy (read _ _)).elim
    exact (mk_le_mk_of_subset sub).trans (mk_range_le.trans_eq hA)
  have branch (t : Arms) (c : B) (d : Cardinal.{u}) (hd : ℵ₀ ≤ d)
      {J : Type u} (L : J → Leaves) (hj : #J ≤ d)
      (hl : ∀ z, c ⊓ F t (some z) ≠ ⊥ → z ∈ range L) :
      #{y | c ⊓ X.bit (arm t) y ≠ ⊥} ≤ d := by
    let f (x : J) := e (.inr (some (L x)))
    have sub : {y | c ⊓ X.bit (arm t) y ≠ ⊥} ⊆ {root} ∪ range f := by
      intro y hy
      obtain ⟨w,rfl⟩ := e.surjective y
      change c ⊓ X.bit (e (.inl t)) (e w) ≠ ⊥ at hy
      rw [read] at hy
      rcases w with u|(_|z)
      · exact (hy (inf_bot_eq _)).elim
      · exact Or.inl rfl
      · obtain ⟨x,rfl⟩ := hl z hy
        exact Or.inr ⟨x,rfl⟩
    exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
      (Cardinal.add_le_of_le hd ((mk_singleton _).trans_le (one_le_aleph0.trans hd))
        (mk_range_le.trans hj)))
  have short (i : I) (k : V) : #{y | a.pick i k ⊓ X.bit (arm (.inr i)) y ≠ ⊥} ≤ b k := by
    apply branch (.inr i) (a.pick i k) (b k) (hi k)
      (fun x : DeltaCount.Stage (b k) => .inr (i,⟨k,x⟩)) (mk_ord_toType _).le
    rintro (w|⟨j,t,x⟩) hy
    · exact (hy (inf_bot_eq _)).elim
    · change a.pick i k ⊓ (if i = j then a.pick i t else ⊥) ≠ ⊥ at hy
      rcases eq_or_ne i j with rfl|hn
      · rw [ite_eq_left rfl] at hy
        rcases eq_or_ne k t with rfl|hne
        · exact ⟨x,rfl⟩
        · exact (hy (disjoint_iff.1 (a.unique i k t hne))).elim
      · rw [ite_eq_right hn] at hy
        exact (hy (inf_bot_eq _)).elim
  refine ⟨X,capStar l X ?_,⟨⟨root,fun i => arm (.inr i),?_,rightBound none,short,?_⟩⟩⟩
  · intro x p
    obtain ⟨((i|i)|z),rfl⟩ := e.surjective x
    · refine ⟨p,le_rfl,lt_of_le_of_lt ?_ (A.below i)⟩
      let back : Fixed → Leaves := Function.extend slot Sum.inr Sum.inl
      let J := DeltaCount.Stage (A.ν i)
      let L : J ⊕ J → Leaves
        | .inl x => .inl ⟨i,x⟩
        | .inr x => back ⟨i,x⟩
      have hJ : #(J ⊕ J) = A.ν i := by
        rw [mk_sum,Cardinal.lift_id,show #J = A.ν i from mk_ord_toType _,
          add_eq_self (A.regular i).aleph0_le]
      apply branch (.inl i) (condition p) (A.ν i) (A.regular i).aleph0_le L hJ.le
      rintro (⟨j,x⟩|w) hy
      · rcases eq_or_ne i j with rfl|hn
        · exact ⟨.inl x,rfl⟩
        · exact (hy (by simp [F,hn])).elim
      · have h : i = (slot w).1 := by
          by_contra hn
          exact hy (by simp [F,hn])
        subst i
        exact ⟨.inr (slot w).2,slot.injective.extend_apply Sum.inr Sum.inl w⟩
    · obtain ⟨q,hq,k,hk⟩ := condition_choose (p := p) (D := a.pick i) (le_top.trans (a.all i).ge)
      refine ⟨q,hq,lt_of_le_of_lt ?_ (ht k)⟩
      apply le_trans _ (short i k)
      apply mk_le_mk_of_subset
      intro y hy he
      exact hy (bot_unique ((inf_le_inf hk le_rfl).trans he.le))
    · refine ⟨p,le_rfl,lt_of_le_of_lt ?_ hr.cof_ord_lt⟩
      apply le_trans _ (rightBound z)
      apply mk_le_mk_of_subset
      intro y hy he
      exact hy (bot_unique (inf_le_right.trans he.le))
  · intro i
    exact read _ _
  · intro i k
    let f (x : DeltaCount.Stage (b k)) := e (.inr (some (.inr (i,⟨k,x⟩))))
    refine ⟨f,?_,?_⟩
    · intro x y h
      have he := Sum.inr.inj (Option.some.inj (Sum.inr.inj (e.injective h)))
      exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj he).2).2
    · intro x
      unfold f arm
      rw [read]
      simp [E,F]

#print axioms fixed_star
end MixedBV
end
