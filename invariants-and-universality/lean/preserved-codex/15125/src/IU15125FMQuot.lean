import IU15125FMBase

namespace InvariantsUniversality.ResidualDetector.Whole

universe u v w
noncomputable section
variable {σ : Signature.{v}} {A D : Type u} [AlgebraOf σ A] [AlgebraOf σ D]

def pull (p : Hom σ A D) (c : Congruence σ D) : Congruence σ A where
  Rel x y := c.Rel (p.toFun x) (p.toFun y)
  refl _ := c.refl _
  symm h := c.symm h
  trans h k := c.trans h k
  compatible o x y h := by
    rw [p.preserves, p.preserves]
    exact c.compatible o _ _ h

def zeroCon (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] : Congruence σ A where
  Rel := Eq
  refl _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  compatible o _ _ h := congrArg (AlgebraOf.eval (σ:=σ) (A:=A) o) (funext h)

theorem onto_models {E : Set (Equation σ)} (hA : ModelsEquations E A)
    (p : Hom σ A D) (hp : Function.Surjective p.toFun) : ModelsEquations E D := by
  intro e he a
  let f := fun i => (hp (a i)).choose
  have hf : (fun i => p.toFun (f i)) = a := funext (fun i => (hp (a i)).choose_spec)
  exact (congrArg e.left.eval hf.symm).trans ((Term.eval_hom p e.left f).symm.trans
    ((congrArg p.toFun (hA e he f)).trans ((Term.eval_hom p e.right f).trans (congrArg e.right.eval hf))))

theorem quotient_models {E : Set (Equation σ)} (hA : ModelsEquations E A) (c : Congruence σ A) :
    ModelsEquations E (Quotient c.coordinateSetoid) :=
  onto_models hA c.quotientHom c.quotientHom_surjective

theorem finite_collect {ι : Type w} [Fintype ι] {R : Type u} [Preorder R] (s : Set R)
    (hs : DirectedOn (· ≤ ·) s) (hs' : s.Nonempty)
    (P : ι → R → Prop) (hm : ∀ i r t, r ≤ t → P i r → P i t)
    (h : ∀ i, ∃ r ∈ s, P i r) : ∃ r ∈ s, ∀ i, P i r := by
  classical
  suffices ∀ q : Finset ι, ∃ r ∈ s, ∀ i ∈ q, P i r by
    simpa using this Finset.univ
  intro q
  induction q using Finset.induction_on with
  | empty => obtain ⟨r,hr⟩ := hs'; exact ⟨r,hr,by simp⟩
  | insert i q _ ih =>
    obtain ⟨r,hr,hq⟩ := ih
    obtain ⟨t,ht,hp⟩ := h i
    obtain ⟨u,hu,hru,htu⟩ := hs r hr t ht
    refine ⟨u,hu,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hm _ _ _ htu hp
    · exact hm _ _ _ hru (hq j hj)

def directedUnion (s : Set (Congruence σ A)) (hs : DirectedOn (· ≤ ·) s)
    (hs' : s.Nonempty) : Congruence σ A where
  Rel x y := ∃ c ∈ s, c.Rel x y
  refl x := by obtain ⟨c,hc⟩ := hs'; exact ⟨c,hc,c.refl x⟩
  symm := by rintro x y ⟨c,hc,h⟩; exact ⟨c,hc,c.symm h⟩
  trans := by
    rintro x y z ⟨c,hc,h⟩ ⟨d,hd,k⟩
    obtain ⟨e,he,hce,hde⟩ := hs c hc d hd
    exact ⟨e,he,e.trans (hce h) (hde k)⟩
  compatible o x y h := by
    obtain ⟨c,hc,hxy⟩ := finite_collect s hs hs' (fun i c => c.Rel (x i) (y i))
      (fun _ _ _ hle h' => hle h') h
    exact ⟨c,hc,c.compatible o _ _ hxy⟩

theorem maximal_sep (c : Congruence σ A) {x y : A} (h : ¬ c.Rel x y) :
    ∃ d : Congruence σ A, c ≤ d ∧ ¬ d.Rel x y ∧
      (∀ e : Congruence σ A, d ≤ e → ¬ e.Rel x y → e ≤ d) ∧ SI σ (Quotient d.coordinateSetoid) := by
  obtain ⟨d,hcd,hd,hm⟩ := zorn_le_nonempty₀ {e : Congruence σ A | ¬ e.Rel x y}
    (fun s hs hc a ha => ⟨directedUnion s hc.directedOn ⟨a,ha⟩,
      fun ⟨e,he,he'⟩ => hs he he', fun e he _ _ h' => ⟨e,he,h'⟩⟩) c h
  refine ⟨d,hcd,hd,fun _ he hk => hm hk he,d.quotientHom.toFun x,d.quotientHom.toFun y,
    fun he => hd ((d.quotientHom_eq_iff _ _).mp he),?_⟩
  rintro θ ⟨b,b',hne,hθ⟩
  obtain ⟨p,rfl⟩ := d.quotientHom_surjective b
  obtain ⟨q,rfl⟩ := d.quotientHom_surjective b'
  have hle : d ≤ pull d.quotientHom θ := by
    intro i j hij
    change θ.Rel _ _
    rw [(d.quotientHom_eq_iff _ _).mpr hij]
    exact θ.refl _
  by_contra h'
  exact hne ((d.quotientHom_eq_iff _ _).mpr ((hm h' hle) hθ))

theorem separate {x y : A} (h : x ≠ y) :
    ∃ c : Congruence σ A, ¬c.Rel x y ∧ SI σ (Quotient c.coordinateSetoid) := by
  obtain ⟨c,_,hc,_,hsi⟩ := maximal_sep (zeroCon σ A) (x:=x) (y:=y) h
  exact ⟨c,hc,hsi⟩

end
end InvariantsUniversality.ResidualDetector.Whole
