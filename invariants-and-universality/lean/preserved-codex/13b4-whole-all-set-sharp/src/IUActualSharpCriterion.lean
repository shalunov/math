import IUActualSharpHeights

/-! A proposed blueprint only names a class of ordinals. We test that class
independently at all levels and on all formulas, including all finite parameters. -/

noncomputable section
namespace IU.CardinalFoundation.Silver

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside CutTemplate
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}} {I : Type} {m n : ℕ}

abbrev Data (κ : Cardinal.{u}) := Values κ Fixed
abbrev om : ZFSet.{u} := (ω : Ordinal.{u}).toZFSet

theorem omega_def (hk : κ.IsInaccessible) : DefF (fun _ : Values κ I => om.{u}) :=
  ⟨fun _ => omega_mem hk,omega_test hk (DefF.var (I := I ⊕ Fin 1) (.inr 0))⟩

theorem apply_def {J : Type} (φ : language.Formula J) (f : J → I) :
    DefP (fun v : Values κ I => Holds κ φ (v ∘ f)) := by
  let := structureOn ∅ (V κ)
  exact ⟨φ.relabel f, fun _ => Formula.realize_relabel⟩

def Point (hk : κ.IsInaccessible) (v : Data κ) (x : ZFSet.{u}) : Prop :=
  x.IsOrdinal ∧ ∃ l : Cell κ, l.val.IsOrdinal ∧ Holds κ limitFormula ![l] ∧
    ∃ w : Values κ (Fin 11), Holds κ (stagePlus hk) (plusEnv v l w) ∧
      Level (V κ) om (v (.inl 2)).val x (w 2).val

theorem point_def (hk : κ.IsInaccessible) (ρ : Fixed → I) (x : I) :
    DefP (fun v : Values κ I => Point hk (v ∘ ρ) (v x).val) := by
  let j : I ⊕ Fin 1 := .inr 0
  let route : Extended → (I ⊕ Fin 1) ⊕ Fin 11 :=
    Sum.map (Sum.map ρ id) id
  have test := apply_def (κ := κ) (stagePlus hk) route
  have level := level_def hk (omega_def hk) (DefF.var (.inl (.inl (ρ (.inl 2)))))
    (DefF.var (.inl (.inl x))) (DefF.var (I := (I ⊕ Fin 1) ⊕ Fin 11) (.inr 2))
  have p := (DefP.ordinalVar (κ := κ) x).and
    (((DefP.ordinalVar j).and ((apply_def limitFormula (fun _ => j)).and
      (test.and level).exs)).ex)
  apply p.congr
  intro v
  refine and_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl (and_congr ?_
    (exists_congr fun w => and_congr ?_ Iff.rfl)))
  · apply iff_of_eq
    congr 1
    funext i
    rw [Fin.eq_zero i]
    rfl
  · have eq : Sum.elim (Sum.elim v (fun _ : Fin 1 => z)) w ∘ route =
        plusEnv (v ∘ ρ) z w := by
      funext i
      rcases i with (i|i)|i <;> rfl
    rw [eq]

variable {A : ZFSet.{u}} {γ a b : Ordinal.{u}}
  [skolemLanguage.{u}.Structure ↥(levels A κ.ord)]
  (B : Bank skolemLanguage (levels A κ.ord) (γ+1).ToType)
  (S : SourceExpansion skolemLanguage (levels A κ.ord) A levels)
  (U : B.Unary A) (laws : HullConclusions S B U)

theorem real_points (hk : κ.IsInaccessible) (hg : γ < κ.ord) (hA : A ∈ V κ)
    (F : Selectors A (levels A κ.ord)) (s : Cell κ)
    (ok : Determined (level := levels) (A := A) (κ := κ) B F hk hg hA s)
    (x : ZFSet.{u}) (hx : x ∈ V κ) :
    Point hk (fixedData F hk hg hA s) x ↔ Heights B x := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  constructor
  · rintro ⟨ord,l,hl,lim,w,h,eq⟩
    have lim' := (realize_limitFormula ∅ _ tr l hl).mp lim
    have lt := ZFSet.mem_vonNeumann.mp l.prop
    have e : (⟨_,ord_mem lt⟩ : Cell κ) = l := Subtype.ext hl.toZFSet_rank_eq
    have p := ok.2 _ lt w (by rw [e];exact h)
    change Level _ om A x _ at eq
    have r := (level_iff hk ⟨A,hA⟩ (w 2) (ZFSet.mem_vonNeumann.mp hx)).mp
      (by rw [ord.toZFSet_rank_eq];exact eq)
    have he : (w 2).val = B.hull l.val.rank := p.2.2.2.2.1
    have er : (B.hull l.val.rank).rank = x.rank :=
      (congrArg ZFSet.rank (he.symm.trans r)).trans (observed.rank_eq _ _)
    exact ⟨⟨⟨_,lt⟩,lim'⟩,by dsimp;rw [er,ord.toZFSet_rank_eq]⟩
  · rintro ⟨i,rfl⟩
    let l : Cell κ := ⟨_,ord_mem i.val.prop⟩
    have ord : l.val.IsOrdinal := ZFSet.isOrdinal_toZFSet _
    obtain ⟨w,h⟩ := (everyStage_iff hk _).mp ok.1 l
      ((realize_ordinalFormula ∅ _ tr l).mpr ord)
    have p := ok.2 _ i.val.prop w h
    refine ⟨ZFSet.isOrdinal_toZFSet _,l,ord,(realize_limitFormula ∅ _ tr l ord).mpr ?_,w,h,?_⟩
    · change Order.IsSuccLimit i.val.val.toZFSet.rank
      rw [Ordinal.rank_toZFSet]
      exact i.prop
    · obtain ⟨_,_,_,_,e,_,r,lt,_⟩ := p
      rw [← e]
      exact (level_iff hk ⟨A,hA⟩ _ lt).mpr r

def GoodClass (κ : Cardinal.{u}) (C : ZFSet.{u} → Prop) (P : ZFSet.{u}) : Prop :=
  (∀ x, C x → x ∈ V κ ∧ x.IsOrdinal) ∧
  (∀ i < κ.ord, ∃ j < κ.ord, i < j ∧ C j.toZFSet) ∧
  ∀ c : Ordinal.{u}, C c.toZFSet →
    Elementary P (levels P c) P (levels P κ.ord) ∧
    ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v w : Fin n → ↥(levels P κ.ord)),
      Align C (levels P c) (Subtype.val ∘ v) (Subtype.val ∘ w) →
        (@Formula.Realize language _ (structureOn P (levels P κ.ord)) _ φ v ↔
         @Formula.Realize language _ (structureOn P (levels P κ.ord)) _ φ w)

def Local (κ : Cardinal.{u}) (C : ZFSet.{u} → Prop) (P : ZFSet.{u}) : Prop :=
  (∀ x, C x → x ∈ V κ ∧ x.IsOrdinal) ∧
  (∀ i < κ.ord, ∃ j < κ.ord, i < j ∧ C j.toZFSet) ∧
  ∀ c d : Ordinal.{u}, C c.toZFSet → C d.toZFSet → c ≤ d →
    Elementary P (levels P c) P (levels P d) ∧
    ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v w : Fin n → ↥(levels P d)),
      Align C (levels P c) (Subtype.val ∘ v) (Subtype.val ∘ w) →
        (@Formula.Realize language _ (structureOn P (levels P d)) _ φ v ↔
         @Formula.Realize language _ (structureOn P (levels P d)) _ φ w)

theorem class_lt {C : ZFSet.{u} → Prop} (sup : ∀ x, C x → x ∈ V κ ∧ x.IsOrdinal)
    {c : Ordinal.{u}} (hc : C c.toZFSet) : c < κ.ord := by
  simpa only [Ordinal.rank_toZFSet] using ZFSet.mem_vonNeumann.mp (sup _ hc).1

theorem local_iff (hk : κ.IsInaccessible) (C : ZFSet.{u} → Prop) (P : ZFSet.{u}) :
    Local κ C P ↔ GoodClass κ C P := by
  constructor
  · rintro ⟨sup,cof,h⟩
    let J := {i : Ordinal.{u} // C i.toZFSet}
    let D := fun i : J => levels P i.val
    have sub (i : J) : D i ⊆ levels P κ.ord := observed.monotone P (class_lt sup i.prop).le
    have mono (i j : J) (h : i ≤ j) : D i ⊆ D j := observed.monotone P h
    have cov (x) (hx : x ∈ levels P κ.ord) : ∃ i : J, x ∈ D i := by
      obtain ⟨a,ha,hm⟩ := (observed.limit_iff P (Cardinal.isSuccLimit_ord hk.aleph0_lt.le) x).mp hx
      obtain ⟨b,_,lt,hb⟩ := cof a ha
      exact ⟨⟨b,hb⟩,observed.monotone P lt.le hm⟩
    have el (i : J) : Elementary P (D i) P (levels P κ.ord) := by
      refine ⟨sub i,fun _ φ v => chain_elementary D sub cov mono ?_ i φ v⟩
      intro j k hjk m ψ w
      exact (h _ _ j.prop k.prop hjk).1.choose_spec ψ w
    refine ⟨sup,cof,fun c hc => ⟨el ⟨c,hc⟩,?_⟩⟩
    intro l φ v w pat
    choose i hi using fun j => cov _ (v j).prop
    choose k hk' using fun j => cov _ (w j).prop
    let a : J := ⟨c,hc⟩
    let R := insert a (Finset.univ.image i ∪ Finset.univ.image k)
    let b := R.max' (Finset.insert_nonempty _ _)
    have ab : a ≤ b := R.le_max' a (Finset.mem_insert_self _ _)
    have ib (j) : i j ≤ b := R.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have kb (j) : k j ≤ b := R.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    let v' (j) : D b := ⟨(v j).val,mono _ _ (ib j) (hi j)⟩
    let w' (j) : D b := ⟨(w j).val,mono _ _ (kb j) (hk' j)⟩
    exact ((el b).choose_spec φ v').trans (((h c b.val hc b.prop ab).2 φ v' w' pat).trans
      ((el b).choose_spec φ w').symm)
  · rintro ⟨sup,cof,h⟩
    refine ⟨sup,cof,fun c d hc hd le => ?_⟩
    have e := (h d hd).1
    have sub := observed.monotone P le
    refine ⟨⟨sub,fun _ φ v => (e.choose_spec φ (inclusion sub ∘ v)).symm.trans
      ((h c hc).1.choose_spec φ v)⟩,?_⟩
    intro l φ v w pat
    exact (e.choose_spec φ v).symm.trans (((h c hc).2 φ (inclusion e.choose ∘ v) (inclusion e.choose ∘ w) pat).trans (e.choose_spec φ w))

include laws in
theorem real_class (hk : κ.IsInaccessible) : GoodClass κ (Heights B) A := by
  apply (local_iff hk _ _).mp
  have sm (i : LimitIndex κ) : (B.hull i.val.val).rank < κ.ord :=
    ZFSet.mem_vonNeumann.mp (laws.2.2.2.2.1 _ i.val.prop).1
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨ord_mem (sm i),ZFSet.isOrdinal_toZFSet _⟩
  · intro i hi
    obtain ⟨j,_,lt,_⟩ := cover_heights B observed S U laws i hi
    exact ⟨_,sm j,lt,j,rfl⟩
  rintro c d ⟨i,hi⟩ ⟨j,hj⟩
  obtain rfl := Ordinal.toZFSet_injective hi
  obtain rfl := Ordinal.toZFSet_injective hj
  rw [← exact_hull B S U laws i.val.val,← exact_hull B S U laws j.val.val]
  intro h
  have ij : i.val.val ≤ j.val.val :=
    le_of_not_gt fun e => h.not_gt (height_lt B S U laws j.prop i.prop e)
  have ei := laws.2.2.2.2.2.2.2.2.1 i
  have ej := laws.2.2.2.2.2.2.2.2.1 j
  have sub : B.hull i.val.val ⊆ B.hull j.val.val := by
    rw [exact_hull B S U laws i.val.val,exact_hull B S U laws j.val.val]
    exact observed.monotone A h
  exact ⟨⟨sub,fun _ φ v => (ej.choose_spec φ (inclusion sub ∘ v)).symm.trans
    (ei.choose_spec φ v)⟩,fun _ φ v w pat => local_tail B S U laws i.prop j.prop ij v w pat φ⟩

def Points (hk : κ.IsInaccessible) (v : Data κ) (x : ZFSet.{u}) : Prop :=
  x ∈ V κ ∧ Point hk v x

include laws in
theorem point_class_eq (hk : κ.IsInaccessible) (hg : γ < κ.ord) (hA : A ∈ V κ)
    (F : Selectors A (levels A κ.ord)) (s : Cell κ)
    (ok : Determined (level := levels) (A := A) (κ := κ) B F hk hg hA s) :
    Points hk (fixedData F hk hg hA s) = Heights B := by
  funext x
  apply propext
  have sup := (real_class B S U laws hk).1
  exact ⟨fun h => (real_points B hk hg hA F s ok x h.1).mp h.2,fun h =>
    ⟨(sup _ h).1,(real_points B hk hg hA F s ok x (sup _ h).1).mpr h⟩⟩

theorem align_lift {C : ZFSet.{u} → Prop} {D E : ZFSet.{u}} {v w : Fin n → ZFSet.{u}}
    (h : Align C D v w) (sub : ∀ y ∈ D, y ∈ E) (same : ∀ y, C y → (y ∈ E ↔ y ∈ D)) :
    Align C E v w := by
  constructor
  · intro j
    rcases h.1 j with ⟨hx,hw⟩|⟨hv,hw,hv',hw'⟩
    · exact Or.inl ⟨sub _ hx,hw⟩
    exact Or.inr ⟨fun z => hv ((same _ hv').mp z),fun z => hw ((same _ hw').mp z),hv',hw'⟩
  · exact fun i j hi hj => h.2 i j (fun r => hi (sub _ r)) (fun r => hj (sub _ r))

theorem translate_tail {P x D E X Y : ZFSet.{u}} {C : ZFSet.{u} → Prop}
    (sub : X ⊆ Y) (inside : D ⊆ E) (same : ∀ y, C y → (y ∈ E ↔ y ∈ D))
    (φ ψ : language.Formula (Fin n))
    (read : ∀ v : Fin n → ↥X,
      @Formula.Realize language _ (structureOn P Y) _ ψ (inclusion sub ∘ v) ↔
      @Formula.Realize language _ (structureOn x X) _ φ v)
    (tail : ∀ v w : Fin n → ↥Y, Align C E (Subtype.val ∘ v) (Subtype.val ∘ w) →
      (@Formula.Realize language _ (structureOn P Y) _ ψ v ↔
       @Formula.Realize language _ (structureOn P Y) _ ψ w))
    (v w : Fin n → ↥X) (h : Align C D (Subtype.val ∘ v) (Subtype.val ∘ w)) :
    @Formula.Realize language _ (structureOn x X) _ φ v ↔
    @Formula.Realize language _ (structureOn x X) _ φ w :=
  (read v).symm.trans ((tail (inclusion sub ∘ v) (inclusion sub ∘ w)
    (align_lift (E := E) h (fun _ hy => inside hy) same)).trans (read w))

theorem interpret_class {P x : ZFSet.{u}} {C : ZFSet.{u} → Prop}
    (cl : GoodClass κ C P)
    (translate : ∀ {n : ℕ}, language.Formula (Fin n) → language.Formula (Fin n))
    (sub : levels x κ.ord ⊆ levels P κ.ord)
    (read : ∀ {n : ℕ} (φ : language.Formula (Fin n)) (v : Fin n → ↥(levels x κ.ord)),
      @Formula.Realize language _ (structureOn P (levels P κ.ord)) _ (translate φ)
        (inclusion sub ∘ v) ↔
      @Formula.Realize language _ (structureOn x (levels x κ.ord)) _ φ v)
    (cuts : ∀ b : Ordinal.{u}, C b.toZFSet → levels x b ⊆ levels P b ∧
        Elementary x (levels x b) x (levels x κ.ord)) :
    GoodClass κ C x := by
  refine ⟨cl.1,cl.2.1,fun b hb => ⟨(cuts b hb).2,?_⟩⟩
  have same (y) (hy : C y) : y ∈ levels P b ↔ y ∈ levels x b := by
    have ey := (cl.1 _ hy).2.toZFSet_rank_eq
    exact (show y.rank.toZFSet ∈ levels P b ↔ y.rank.toZFSet ∈ levels x b by
      rw [observed.toZFSet_mem_iff,observed.toZFSet_mem_iff]) |>.trans (Iff.rfl) |>
      (fun z => by rwa [ey] at z)
  intro m φ v w h
  exact translate_tail (P := P) (x := x) sub (cuts b hb).1 same φ (translate φ)
    (read φ) ((cl.2.2 b hb).2 (translate φ)) v w h

theorem root_class (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord)
    (bound : A ⊆ γ.toZFSet) (hg : γ < κ.ord) (hA : A ∈ V κ)
    {T : ZFSet.{u}} (f : a.ToType ≃ ↥T) (j : a.ToType) (R : a.ToType → a.ToType → Prop)
    (trans : T.IsTransitive) (edges : ∀ i l, R i l ↔ (f i).val ∈ (f l).val)
    (track : A = ordinalTrack R j) (root : OnRoot a j R (f j).val hk A γ hg hA)
    (checks : Checks B S U hk hg hA) :
    GoodClass κ (Heights B) (f j).val := by
  let M : Internal.World.{u} := ⟨levels,A,κ,γ,observed,hk,good,bound,hg⟩
  obtain ⟨sub,read⟩ := root_truth M f R trans edges j track
  have cl := real_class B S U checks.1 hk
  refine interpret_class cl atRoot.{u} sub read ?_
  rintro c ⟨i,e⟩
  obtain rfl := Ordinal.toZFSet_injective e
  obtain ⟨_,he,_,incl,el⟩ := (root.2.2 S B U checks).1 i
  exact ⟨fun y hy => Eq.mp (congrArg (fun R' => y ∈ R') he) (incl hy),el⟩

end IU.CardinalFoundation.Silver
