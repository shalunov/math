import IU15125FMDelta

/-! The power construction of Freese and McKenzie, Theorem 10.14,
specialized to a subdirectly irreducible algebra. The index none is
the distinguished coordinate. We distinguish the other coordinates
directly by functions into the separating quotient. -/

open scoped Cardinal Classical

namespace InvariantsUniversality.ResidualDetector.Whole

universe u v

noncomputable section

namespace Power

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]
variable {I : Type u} {γ β : Congruence σ A}

def B (γ : Congruence σ A) (I : Type u) :=
  {x : Option I → A // ∀ i j, γ.Rel (x i) (x j)}

instance (γ : Congruence σ A) (I : Type u) : AlgebraOf σ (B γ I) where
  eval o a := ⟨fun i => AlgebraOf.eval (σ:=σ) o (fun l => (a l).val i),
    fun i j => γ.compatible o _ _ (fun l => (a l).property i j)⟩

def pr (γ : Congruence σ A) (i : Option I) : Hom σ (B γ I) A where
  toFun x := x.val i
  preserves _ _ := rfl

def diag (γ : Congruence σ A) (I : Type u) : Hom σ A (B γ I) where
  toFun a := ⟨fun _ => a, fun _ _ => γ.refl a⟩
  preserves _ _ := rfl

theorem models {T : Set (Equation σ)} (hA : ModelsEquations T A) (γ : Congruence σ A)
    (I : Type u) : ModelsEquations T (B γ I) := by
  intro e he a
  apply Subtype.ext
  funext i
  exact (Term.eval_hom (pr γ i) e.left a).trans
    ((hA e he _).trans (Term.eval_hom (pr γ i) e.right a).symm)

/-- The congruence of agreement at coordinates in a specified set. -/
def fixed (γ : Congruence σ A) (P : Option I → Prop) : Congruence σ (B γ I) where
  Rel x y := ∀ i, P i → x.val i = y.val i
  refl _ _ _ := rfl
  symm h i hi := (h i hi).symm
  trans h k i hi := (h i hi).trans (k i hi)
  compatible o _ _ h i hi :=
    congrArg (AlgebraOf.eval (σ:=σ) (A:=A) o) (funext (fun l => h l i hi))

abbrev exceptAt (γ : Congruence σ A) (i : Option I) :=
  fixed γ (fun k => k ≠ i)

abbrev exceptTwo (γ : Congruence σ A) (i : I) :=
  fixed γ (fun k => k ≠ none ∧ k ≠ some i)

section Joins

variable {D : Type u} [AlgebraOf σ D] (K : I → Congruence σ D)

/-- A finite join written using the defining universal property. -/
def piece (s : Finset I) : Congruence σ D where
  Rel x y := ∀ c : Congruence σ D, (∀ i ∈ s, K i ≤ c) → c.Rel x y
  refl x c _ := c.refl x
  symm h c hc := c.symm (h c hc)
  trans h k c hc := c.trans (h c hc) (k c hc)
  compatible o x y h c hc := c.compatible o x y (fun l => h l c hc)

theorem piece_mono {s t : Finset I} (h : s ⊆ t) : piece K s ≤ piece K t :=
  fun _ _ e c hc => e c (fun i hi => hc i (h hi))

/-- Arbitrary joins reduce to finite witnesses since every operation has
finite arity. -/
def generated : Congruence σ D where
  Rel x y := ∃ s : Finset I, (piece K s).Rel x y
  refl x := ⟨∅,(piece K ∅).refl x⟩
  symm h := by
    obtain ⟨s,hs⟩ := h
    exact ⟨s,(piece K s).symm hs⟩
  trans h k := by
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := k
    exact ⟨s ∪ t,(piece K _).trans (piece_mono K Finset.subset_union_left hs)
      (piece_mono K Finset.subset_union_right ht)⟩
  compatible o x y h := by
    choose s hs using h
    refine ⟨Finset.univ.biUnion s, (piece K _).compatible o x y ?_⟩
    intro l
    exact piece_mono K (fun j hj => Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hj⟩) (hs l)

theorem le_generated (i : I) : K i ≤ generated K :=
  fun _ _ h => ⟨{i},fun _ hc => hc i (Finset.mem_singleton_self _) h⟩

end Joins

/-- Independence in the modular lattice. A family supported on pairs
{none,i}, each injective off the distinguished coordinate, retains that
property under arbitrary joins. -/
theorem independence [IsModularLattice (Congruence σ (B γ I))]
    (K : I → Congruence σ (B γ I))
    (hK : ∀ i, K i ≤ exceptTwo γ i)
    (hsep : ∀ (i : I) (x y : B γ I), (K i).Rel x y →
      (exceptAt γ none).Rel x y → x = y)
    {x y : B γ I} (h : (generated K).Rel x y) (hr : (exceptAt γ none).Rel x y) :
    x = y := by
  obtain ⟨s,hs⟩ := h
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    exact Subtype.ext (funext (hs (fixed γ (fun _ => True)) (by simp) · trivial))
  | insert i s hi ih =>
    have hj : (K i ⊔ piece K s).Rel x y := by
      apply hs
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact le_sup_left
      · have hle : K j ≤ piece K s := fun _ _ e _ hc => hc j hjs e
        exact hle.trans le_sup_right
    have hfix : piece K s ≤ (pr γ (some i)).ker := by
      intro a b hab
      apply hab
      intro j hj a b he
      exact hK j he (some i) ⟨by simp,fun h => hi ((Option.some.inj h).symm ▸ hj)⟩
    have hm : exceptTwo γ i ⊓ piece K s ≤ K i := by
      intro a b hab
      have e : a = b := by
        refine ih ?_ hab.2
        intro k hk
        by_cases hki : k = some i
        · subst k
          exact hfix hab.2
        exact hab.1 k ⟨hk,hki⟩
      rw [e]
      exact (K i).refl _
    have hsup : (K i ⊔ piece K s) ⊓ exceptTwo γ i ≤ K i := by
      rw [sup_inf_assoc_of_le (piece K s) (hK i), inf_comm]
      exact sup_le le_rfl hm
    exact hsep i x y (hsup ⟨hj,fun k hk => hr k hk.1⟩) hr

/-- Insert a distinguished value at the coordinates satisfying P. -/
def splice (P : Option I → Prop) (p : Pair γ) : B γ I :=
  ⟨fun k => if P k then p.val.1 else p.val.2, by
    intro i j
    dsimp only
    split <;> split
    · exact γ.refl _
    · exact p.property
    · exact γ.symm p.property
    · exact γ.refl _⟩

theorem splice_at {P : Option I → Prop} (p : Pair γ) {i : Option I} (hi : P i) :
    (splice P p).val i = p.val.1 := ite_eq_left hi

theorem splice_off {P : Option I → Prop} (p : Pair γ) {i : Option I} (hi : ¬P i) :
    (splice P p).val i = p.val.2 := ite_eq_right hi

def probe (i : I) (p : Pair γ) : B γ I := splice (fun k => k = some i) p

def pairPr (i : I) (x : B γ I) : Pair γ :=
  ⟨(x.val none,x.val (some i)),x.property _ _⟩

def copies (d : Congruence σ (Pair γ)) (i : I) : Congruence σ (B γ I) where
  Rel x y := d.Rel (pairPr i x) (pairPr i y) ∧ (exceptTwo γ i).Rel x y
  refl x := ⟨d.refl _, (exceptTwo γ i).refl x⟩
  symm h := ⟨d.symm h.1, (exceptTwo γ i).symm h.2⟩
  trans h k := ⟨d.trans h.1 k.1, (exceptTwo γ i).trans h.2 k.2⟩
  compatible o a b h := ⟨d.compatible o (fun l => pairPr i (a l))
    (fun l => pairPr i (b l)) (fun l => (h l).1),
    (exceptTwo γ i).compatible o a b (fun l => (h l).2)⟩

def root (I : Type u) (p : Pair γ) : B γ I := splice (fun k => k = none) p

theorem root_separated [IsModularLattice (Congruence σ (B γ I))]
    (d : Congruence σ (Pair γ))
    (hsep : ∀ p q, d.Rel p q → p.val.2 = q.val.2 → p = q)
    (p : Pair γ) (hne : p.val.1 ≠ p.val.2) :
    ¬ (generated (I:=I) (copies d)).Rel (root I p) ((diag γ I).toFun p.val.2) := by
  intro h
  have he : root I p = (diag γ I).toFun p.val.2 := by
    refine independence (copies d) (fun _ _ _ e => e.2) ?_ h ?_
    · intro i x y hxy hrest
      have eq := hsep _ _ hxy.1 (hrest (some i) (by simp))
      apply Subtype.ext
      funext k
      cases k with
      | none => exact congrArg (fun p : Pair γ => p.val.1) eq
      | some j => exact hrest _ (by simp)
    · intro i hi
      exact splice_off p hi
  apply hne
  exact (splice_at (P:=fun k : Option I => k = none) p rfl).symm.trans
    (congrArg (fun x : B γ I => x.val none) he)

/-- Pull a congruence back to the diagonal copy. -/
def onDiag (L : Congruence σ (B γ I)) : Congruence σ A where
  Rel a b := L.Rel ((diag γ I).toFun a) ((diag γ I).toFun b)
  refl _ := L.refl _
  symm h := L.symm h
  trans h k := L.trans h k
  compatible o a b h := L.compatible o (fun l => (diag γ I).toFun (a l))
    (fun l => (diag γ I).toFun (b l)) h

/-- By modularity, any identification of a nontrivial pair supported on
one coordinate propagates to the fixed monolith pair there. -/
theorem single_pair [IsModularLattice (Congruence σ (B γ I))]
    (L : Congruence σ (B γ I)) (i : Option I) {a b : A}
    (hsi : ∀ c : Congruence σ A, (∃ x y, x ≠ y ∧ c.Rel x y) → c.Rel a b)
    {x y : B γ I} (hL : L.Rel x y) (hf : (exceptAt γ i).Rel x y) (hne : x ≠ y)
    {z w : B γ I} (hz : z.val i = a) (hw : w.val i = b)
    (hf' : (exceptAt γ i).Rel z w) : L.Rel z w := by
  let F := exceptAt γ i
  let R := (pr γ i).ker
  let D := L ⊓ F
  let U := D ⊔ R
  have hR : R ≤ U := le_sup_right
  have hD : D ≤ U := le_sup_left
  have lift (s t : B γ I) (e : U.Rel s t) : (onDiag U).Rel (s.val i) (t.val i) :=
    U.trans (hR (show R.Rel ((diag γ I).toFun (s.val i)) s from rfl))
      (U.trans e (hR (show R.Rel t ((diag γ I).toFun (t.val i)) from rfl)))
  have hxy : x.val i ≠ y.val i := by
    intro h
    apply hne
    apply Subtype.ext
    funext j
    by_cases hji : j = i
    · subst j
      exact h
    exact hf j hji
  have hab := hsi (onDiag U) ⟨x.val i,y.val i,hxy,lift x y (hD ⟨hL,hf⟩)⟩
  have hu : U.Rel z w :=
    U.trans (hR (show R.Rel z ((diag γ I).toFun a) from hz))
      (U.trans hab (hR (show R.Rel ((diag γ I).toFun b) w from hw.symm)))
  have hr : R ⊓ F ≤ D := by
    intro s t e
    have hst : s = t := by
      apply Subtype.ext
      funext j
      by_cases hji : j = i
      · subst j
        exact e.1
      exact e.2 j hji
    rw [hst]
    exact D.refl _
  have hm : U ⊓ F = D :=
    (sup_inf_assoc_of_le R (show D ≤ F from inf_le_right)).trans (sup_eq_left.mpr hr)
  have e : (U ⊓ F).Rel z w := ⟨hu,hf'⟩
  rw [hm] at e
  exact e.1

/-- The lifted copies of Δ identify the constant tuple with a simultaneous
change at the root and coordinate i. Any nonzero identification supported
on i would then collapse the chosen root pair. -/
theorem single_separated [IsModularLattice (Congruence σ (B γ I))]
    (d : Congruence σ (Pair γ)) (L : Congruence σ (B γ I))
    (hsub : generated (copies d) ≤ L) (p : Pair γ)
    (hdiag : d.Rel ⟨(p.val.1,p.val.1),γ.refl p.val.1⟩ ⟨(p.val.2,p.val.2),γ.refl p.val.2⟩)
    (hroot : ¬ L.Rel (root I p) ((diag γ I).toFun p.val.2))
    (hsi : ∀ c : Congruence σ A, (∃ x y, x ≠ y ∧ c.Rel x y) → c.Rel p.val.1 p.val.2)
    (i : I) {x y : B γ I} (e : L.Rel x y) (h : (exceptAt γ (some i)).Rel x y) :
    x = y := by
  by_contra hx
  let z := splice (fun k => k = none ∨ k = some i) p
  have hzn : z.val none = p.val.1 := splice_at p (Or.inl rfl)
  have hzi : z.val (some i) = p.val.1 := splice_at p (Or.inr rfl)
  have hpair : pairPr i z = ⟨(p.val.1,p.val.1),γ.refl p.val.1⟩ :=
    Subtype.ext (Prod.ext hzn hzi)
  have hcopy : (copies d i).Rel z ((diag γ I).toFun p.val.2) := by
    refine ⟨?_,fun k hk => splice_off p (not_or.mpr hk)⟩
    rw [hpair]
    exact hdiag
  have hzroot : L.Rel z (root I p) := by
    refine single_pair L (some i) hsi e h hx hzi (splice_off p (by simp)) ?_
    intro k hk
    by_cases hkn : k = none
    · subst k
      exact hzn.trans (splice_at p rfl).symm
    exact (splice_off p (not_or.mpr ⟨hkn,hk⟩)).trans (splice_off p hkn).symm
  exact hroot (L.trans (L.symm hzroot) (hsub (le_generated (copies d) i hcopy)))

/-- Lifting a term-condition matrix to the power. The rows vary only
at i, while the two columns are L-related. -/
theorem lift_matrix (L : Congruence σ (B γ I)) {i j : I} (hne : i ≠ j)
    (hprobe : ∀ p : Pair γ, L.Rel (probe j p) (probe i p))
    {a b c d : A} (hm : Mat γ γ a b c d) :
    ∃ x y z w : B γ I,
      x.val (some i) = a ∧ y.val (some i) = b ∧ z.val (some i) = c ∧ w.val (some i) = d ∧
      (exceptAt γ (some i)).Rel x y ∧ (exceptAt γ (some i)).Rel z w ∧ L.Rel x z ∧ L.Rel y w := by
  induction hm with
  | @row a b h =>
    let p : Pair γ := ⟨(b,a),γ.symm h⟩
    have hj : (probe j p).val (some i) = a := splice_off p (fun e => hne (Option.some.inj e))
    have hi : (probe i p).val (some i) = b := splice_at p rfl
    exact ⟨probe j p,probe j p,probe i p,probe i p,hj,hj,hi,hi,
      (exceptAt γ _).refl _, (exceptAt γ _).refl _,hprobe p,hprobe p⟩
  | @col a b h =>
    let p : Pair γ := ⟨(b,a),γ.symm h⟩
    let x := (diag γ I).toFun a
    have hi : (probe i p).val (some i) = b := splice_at p rfl
    have hx : (exceptAt γ (some i)).Rel x (probe i p) :=
      fun k hk => (splice_off p hk).symm
    exact ⟨x,probe i p,x,probe i p,rfl,hi,rfl,hi,hx,hx,L.refl _,L.refl _⟩
  | app o a b c d _ ih =>
    choose x y z w h using ih
    let f := AlgebraOf.eval (σ:=σ) (A:=B γ I) o
    let g := AlgebraOf.eval (σ:=σ) (A:=A) o
    let F := exceptAt γ (some i)
    exact ⟨f x,f y,f z,f w,
      congrArg g (funext (fun l => (h l).1)),
      congrArg g (funext (fun l => (h l).2.1)),
      congrArg g (funext (fun l => (h l).2.2.1)),
      congrArg g (funext (fun l => (h l).2.2.2.1)),
      F.compatible o x y (fun l => (h l).2.2.2.2.1),
      F.compatible o z w (fun l => (h l).2.2.2.2.2.1),
      L.compatible o x z (fun l => (h l).2.2.2.2.2.2.1),
      L.compatible o y w (fun l => (h l).2.2.2.2.2.2.2)⟩

theorem probes_force_C (L : Congruence σ (B γ I)) {i j : I} (hne : i ≠ j)
    (hprobe : ∀ p : Pair γ, L.Rel (probe j p) (probe i p))
    (hsep : ∀ {x y}, L.Rel x y → (exceptAt γ (some i)).Rel x y → x = y) : C γ γ := by
  intro a b c d hm he
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hxy,hzw,hxz,hyw⟩ := lift_matrix L hne hprobe hm
  have e : x = y := by
    apply Subtype.ext
    funext k
    by_cases hk : k = some i
    · subst k
      exact hx.trans (he.trans hy.symm)
    exact hxy k hk
  subst y
  have ezw := hsep (L.trans (L.symm hxz) hyw) hzw
  exact hz.symm.trans ((congrArg (fun t : B γ I => t.val (some i)) ezw).trans hw)

end Power

open Power

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- Theorem 10.14, in the SI situation needed in Theorem 10.15. If
self-centralization fails, every set of indices injects into the space
of maps from γ to a single SI quotient of the power. Cantor gives a
contradiction to a cardinal bound on SI sizes. -/
theorem power_C_of_delta {E : Set (Equation σ)} (hCM : EquationsCongruenceModular E A)
    (hA : ModelsEquations E A) (rs : RS.{u,v} E) (β γ : Congruence σ A)
    (d : Congruence σ (Pair γ))
    (hdiag : ∀ a b, β.Rel a b → d.Rel ⟨(a,a),γ.refl a⟩ ⟨(b,b),γ.refl b⟩)
    (hsep : ∀ p q, d.Rel p q → p.val.2 = q.val.2 → p = q)
    (hle : β ≤ γ) {a b : A} (hne : a ≠ b) (hab : β.Rel a b)
    (hsi : ∀ c : Congruence σ A, (∃ x y, x ≠ y ∧ c.Rel x y) → c.Rel a b) : C γ γ := by
  obtain ⟨κ,hκ⟩ := rs
  let I := Set (Pair γ → κ.out)
  let p : Pair γ := ⟨(a,b),hle hab⟩
  have hB := models hA γ I
  let _ := hCM (B γ I) hB
  obtain ⟨L,hsub,hroot,_,hsi'⟩ :=
    maximal_sep _ (root_separated (I:=I) d hsep p hne)
  have hbound := hκ _ (quotient_models hB L) hsi'
  rw [← Cardinal.mk_out κ] at hbound
  obtain ⟨f⟩ := hbound
  let g (i : I) (q : Pair γ) : κ.out := f (L.quotientHom.toFun (probe i q))
  by_contra hn
  apply Function.cantor_injective g
  intro i j he
  by_contra hij
  have hprobe : ∀ q : Pair γ, L.Rel (probe j q) (probe i q) :=
    fun q => (L.quotientHom_eq_iff _ _).mp (f.injective (congrFun he.symm q))
  apply hn
  apply probes_force_C L hij hprobe
  exact single_separated d L hsub p (hdiag _ _ hab) hroot hsi i

theorem power_C {E : Set (Equation σ)} (hCM : EquationsCongruenceModular E A)
    (hA : ModelsEquations E A) (rs : RS.{u,v} E) (β γ : Congruence σ A)
    (hc : C β γ) (hle : β ≤ γ) {a b : A} (hne : a ≠ b) (hab : β.Rel a b)
    (hsi : ∀ c : Congruence σ A, (∃ x y, x ≠ y ∧ c.Rel x y) → c.Rel a b) : C γ γ := by
  obtain ⟨d,hdiag,hsep⟩ := delta_exists hCM hA β γ hc
  exact power_C_of_delta hCM hA rs β γ d hdiag hsep hle hne hab hsi

end
end InvariantsUniversality.ResidualDetector.Whole
