import BranchGuests1639

/-! Only finite positive equalities and one separated pair are needed
for the two algebraic interval tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

variable {I : Type} {D : I → Type} [∀ i, Group (D i)]

structure Passage (f : G →* H) (u : ∀ i, G →* D i) : Prop where
  yes : ∀ x y, (∀ i, u i x = u i y) → f x = f y
  no : ∀ x y, (∀ i, u i x ≠ u i y) → f x ≠ f y

structure System (n : ℕ) where
  phi : ∀ (G : Type) [Group G], Bool → (Fin n → G) → (Fin n → G) → Prop
  psi : ∀ (G : Type) [Group G], (Fin n → G) → (Fin n → G) → (Fin n → G) → Prop
  exclude : ∀ (G : Type) [Group G], IntervalExclusion (phi G) (psi G)
  pair : ∀ {G H I : Type} [Group G] [Group H] {D : I → Type} [∀ i, Group (D i)]
    {f : G →* H} {u : ∀ i, G →* D i}, Passage f u → ∀ b (a c : Fin n → G),
      (∀ i, phi _ b (u i ∘ a) (u i ∘ c)) → phi _ b (f ∘ a) (f ∘ c)
  triple : ∀ {G H I : Type} [Group G] [Group H] {D : I → Type} [∀ i, Group (D i)]
    {f : G →* H} {u : ∀ i, G →* D i}, Passage f u → ∀ (a c d : Fin n → G),
      (∀ i, psi _ (u i ∘ a) (u i ∘ c) (u i ∘ d)) → psi _ (f ∘ a) (f ∘ c) (f ∘ d)

def repeated : System 5 where
  phi _ _ := Conjugation.phi
  psi _ _ := Conjugation.psi
  exclude := Conjugation.exclusion
  pair := by
    intro G H I _ _ D _ f u h b a c hyp
    cases b <;> simp only [Conjugation.phi,Function.comp_apply,← map_inv,← map_mul] at *
    · exact h.yes _ _ hyp
    exact ⟨h.yes _ _ (fun i => (hyp i).1),h.yes _ _ (fun i => (hyp i).2)⟩
  triple := by
    intro G H I _ _ D _ f u h a c d hyp
    simp only [Conjugation.psi,Function.comp_apply,← map_inv,← map_mul] at *
    exact ⟨h.yes _ _ (fun i => (hyp i).1),h.no _ _ (fun i => (hyp i).2)⟩

def exceptional : System 13 where
  phi _ _ := Cube.Element.phi
  psi _ _ := Cube.Element.psi
  exclude := Cube.Element.exclusion
  pair := by
    intro G H I _ _ D _ f u h b a c hyp
    cases b <;> simp only [Cube.Element.phi,Function.comp_apply,← map_inv,← map_mul] at *
    · exact ⟨h.yes _ _ (fun i => (hyp i).1),h.yes _ _ (fun i => (hyp i).2)⟩
    exact ⟨⟨h.yes _ _ (fun i => (hyp i).1.1),h.yes _ _ (fun i => (hyp i).1.2)⟩,
      ⟨h.yes _ _ (fun i => (hyp i).2.1),h.yes _ _ (fun i => (hyp i).2.2)⟩⟩
  triple := by
    intro G H I _ _ D _ f u h a c d hyp
    simp only [Cube.Element.psi,Commute,SemiconjBy,Function.comp_apply,← map_mul] at *
    exact ⟨h.yes _ _ (fun i => (hyp i).1),h.no _ _ (fun i => (hyp i).2)⟩

def valid (S : System n) (E : EqValue B G) (b : Bool) (x y : Fin n → G) (p : B) :=
  ∀ q ≤ p, ⊥ < q → S.phi _ b ((con q E).mk' ∘ x) ((con q E).mk' ∘ y)

def evt (S : System n) (E : EqValue B G) (b : Bool) (x y : Fin n → G) :=
  ⨆ p : {p // valid S E b x y p}, p.val

def eqT (E : EqValue B G) (x y : Fin n → G) := ⨅ i, E.eq (x i) (y i)

variable {E : EqValue B G} {x y z : Fin n → G} {S : System n} {b : Bool}

theorem proj_tuple (he : p ≤ eqT E x y) :
    (con p E).mk' ∘ x = (con p E).mk' ∘ y :=
  funext fun i => (project_eq p E _ _).mpr (he.trans (iInf_le _ i))

theorem evt_intro (h : valid S E b x y p) : p ≤ evt S E b x y :=
  le_iSup (fun p : {p // valid S E b x y p} => p.val) ⟨p,h⟩

theorem evt_part (hp : ⊥ < p) (h : p ≤ evt S E b x y) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ valid S E b x y q := by
  obtain ⟨d,hd⟩ := refine_sup h hp
  exact ⟨_,hd,inf_le_left,fun _ e => d.property _ (e.trans inf_le_right)⟩

theorem host_test (S : System n) (E : EqValue B G) (h : Net K E) :
    ∃ T : Test B (Fin n → G), T.phi = evt S E := by
  let : Nonempty Tag := ⟨zeroSlot second_regular.aleph0_le⟩
  obtain ⟨v,hv⟩ := h
  let e := toOrdinalSlots (interval_finite_tuple_card second_regular.aleph0_le
    (show #Tag ≤ K from (mk_ord_toType _).le) n)
  let w (j : Tag) := v ∘ Function.invFun e j
  have hn (x : Fin n → G) : ⊤ ≤ ⨆ i, eqT E x (w i) := by
    choose f hf using fun j => Index.select _ (hv (x j))
    refine (IU1638.tuple_total f).ge.trans (iSup_le fun t => le_iSup_of_le (e t) ?_)
    unfold w
    rw [Function.leftInverse_invFun e.injective]
    exact iInf_mono fun i => (top_inf_eq _).ge.trans (hf i _)
  refine ⟨⟨eqT E,w,hn,fun x y => iInf_mono fun i => (E.symm _ _).le,
    fun _ _ _ => le_iInf fun i => (inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans (E.trans _ _ _),
    evt S E,?_,?_⟩,rfl⟩
  · intro b x y z
    refine split_join inf_le_right fun d _ he hd => evt_intro fun q hq hp => ?_
    rw [← proj_tuple ((hq.trans he).trans inf_le_left)]
    exact d.property q (hq.trans hd) hp
  intro b x y z
  refine split_join inf_le_right fun d _ he hd => evt_intro fun q hq hp => ?_
  rw [← proj_tuple ((hq.trans he).trans inf_le_left)]
  exact d.property q (hq.trans hd) hp

end IU1639.NamedGroup.Successive
