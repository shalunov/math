import IU1636Restriction

/-! A checked list covers all real names locally, even though the set
of all names in the ambient universe can be larger than Λ. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 EastonBV EastonBV.Name
open IU1633.Names
variable {A : Type} [CompleteBooleanAlgebra A]

def RealList (A : Type) [CompleteBooleanAlgebra A] : Prop :=
  ∃ f : Labels → RealName A, ∀ x : RealName A,
    ∃ a : Index A Labels, ∀ i, Agree (a.piece i) x (f i)

theorem real_list {P : Type} [Preorder P] {F : Table P} {e : Roster}
    (hc : SparseSpectrum.ClosedBelow nu P) (hp : lam ^ ℵ₀ = lam)
    (he : Function.Surjective e) : RealList (PosetRO (Pair F e)) := by
  have sz : #Labels = #(ℕ → Code) := by
    simp only [Code,mk_arrow,lift_id,mk_nat,label_card,hp]
  obtain ⟨c⟩ := Cardinal.eq.mp sz
  let : Nonempty Labels := ⟨zeroColor uncountable_lam.le⟩
  refine ⟨fun i n => read F e (c i n),fun x => ?_⟩
  choose a ha using fun n => read_old hc he (x n)
  obtain ⟨s,hs⟩ := short_choice hc a
  let u : Index (PosetRO P) Labels :=
    ⟨fun i => s.piece (c i), (c.surjective.iSup_comp s.piece).trans s.total,
      fun _ _ h => s.apart (c.injective.ne h)⟩
  exact ⟨raised F e u,fun i n => cut_eq (ha n (c i n)) (pull_order.mpr (hs (c i) n))⟩

theorem named_continuum (h : RealList A) (hl : Lower A lam)
    (hp : (cardinalCollapseTruth lam : A) = ⊥) : NamedContinuum A lam := by
  obtain ⟨f,hf⟩ := h
  let R := namedFamilyValues (fun i => real (f i))
  have hr : AllReals R := by
    intro x
    rw [show R = namedFamilyValues (fun i => real (f i)) from rfl,range_mem]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      have hs : beq x (real (f i)) ≤ sub x (real (f i)) := by rw [beq_iff]; exact inf_le_left
      have ht : beq x (real (f i)) ≤ sub (real (f i)) (check (roster NatKey)) :=
        le_top.trans (subset_typed _).ge
      exact le_iInf fun j => le_himp_iff.mpr
        ((le_inf inf_le_left (sub_apply hs j)).trans (mem_congr_set ht))
    obtain ⟨a,ha⟩ := hf (stream x)
    refine pieces_cases a fun i => le_iSup_of_le i ?_
    exact (le_inf (inf_le_left.trans (normalize_real le_rfl))
      (inf_le_right.trans (real_eq.mpr (ha i)))).trans (beq_trans _ _ _)
  exact ⟨hp,R,hr,range_small _ (zeroColor uncountable_lam.le),onto_of_lower hr hl⟩

/-- A left inverse of the injected reals on every local piece. -/
theorem inverse_lower (hl : Lower A lam) :
    ∃ r : Labels → RealName A, ∃ d : RealName A → Index A Labels,
    ∀ x i p, Agree p x (r i) → p ≤ (d x).piece i := by
  obtain ⟨r,hr⟩ := hl
  let : Nonempty Labels := ⟨zeroColor uncountable_lam.le⟩
  let v (x : RealName A) (i : Labels) := RealCount.coincide x (r i)
  choose d hd using fun x => Index.select (v x) le_rfl
  refine ⟨r,d,fun x i p h => pieces_cases (d x) fun j => ?_⟩
  by_cases he : i = j
  · subst j
    exact inf_le_right
  have hj : p ⊓ (d x).piece j ≤ v x j :=
    (le_inf (inf_le_left.trans ((RealCount.below.mpr h).trans (le_iSup (v x) i)))
      inf_le_right).trans (hd x j)
  have hz := hr i j he (p ⊓ (d x).piece j) (fun n =>
    ((RealCount.restrictAgree h inf_le_left) n).symm.trans ((RealCount.below.mp hj) n))
  exact hz.le.trans bot_le

def Streams (A : Type) [CompleteBooleanAlgebra A] : Prop :=
  ∃ f : Labels → ℕ → Index A Labels, ∀ t : ℕ → Index A Labels,
    (⨆ i, ⨅ n, (t n).agree (f i n)) = ⊤

theorem streams (h : RealList A) (hl : Lower A lam) : Streams A := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨r,d,hd⟩ := inverse_lower hl
  refine ⟨fun i n => d (row (f i) n), fun t => ?_⟩
  obtain ⟨a,ha⟩ := hf (bundle fun n => realOfColor r (t n))
  refine top_unique (a.total.ge.trans (iSup_mono fun i => le_iInf fun n => ?_))
  refine pieces_cases (t n) fun j => le_iSup_of_le j (le_inf inf_le_right (hd _ _ _ ?_))
  have hr : Agree (a.piece i) (realOfColor r (t n)) (row (f i) n) := by
    rw [← row_bundle (fun n => realOfColor r (t n)) n]
    exact fun k => ha i (Nat.pair n k)
  exact fun k => ((RealCount.restrictAgree hr inf_le_left) k).symm.trans
    (realOfColor_at r (t n) j inf_le_right k)

theorem final_square {P : Type} [Preorder P] (h : RealList (PosetRO P)) (hl : Lower (PosetRO P) lam)
    {W : Name (PosetRO P)} (hw : NamedDecoder W) : ColorSquare P Labels Labels := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨r,d,hd⟩ := inverse_lower hl
  let duo {X : Type} (a b : X) (k : Fin 2) := if k = 0 then a else b
  let T := test (I := Fin 2) W
  refine ⟨fun i j => d (readRows T (duo (f i) (f j))),fun t => ?_⟩
  obtain ⟨g,hg⟩ := hw.2.2.2.2 (fun x => realOfColor r (t (x 0) (x 1)))
  choose a ha using fun k x => hf (g k x)
  refine ⟨a 0,a 1,fun x y i j b => hd _ _ _ ?_⟩
  let z := duo x y
  let p := (a 0 x).piece i ⊓ (a 1 y).piece j ⊓ (t x y).piece b
  have he : Agree p (readRows T (fun k => g k (axis k z))) (r b) := by
    unfold T
    rw [← hg z]
    exact realOfColor_at r _ b inf_le_right
  have hx (k : Fin 2) : Agree p (duo (f i) (f j) k) (g k (axis k z)) := by
    fin_cases k
    · exact fun n => ((RealCount.restrictAgree (ha 0 x i)
        (show p ≤ _ from inf_le_left.trans inf_le_left)) n).symm
    · exact fun n => ((RealCount.restrictAgree (ha 1 y j)
        (show p ≤ _ from inf_le_left.trans inf_le_right)) n).symm
  intro n
  exact (test_ext W p (fun k => row (duo (f i) (f j) k) n)
    (fun k => row (g k (axis k z)) n) (fun k m => hx k (Nat.pair n m))).trans (he n)
end IU.Model1636.Steps
