import GenericFamilies1794

/-! Finite ground products and values of the interpreted functions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ : Cardinal.{u}} {G : Generic M B}

def Roster (G : Generic M B) (κ : Cardinal.{u}) : Prop :=
  (∀ i : Color κ, Has M i → Own M (checked B i)) ∧
  ∀ x : Name B, Own M x → (In G x (ord B κ) ↔
    ∃ i : Trace M (Color κ), Same G x (checked B i.val))

theorem roster (κ : Cardinal.{u}) : ∀ᶠ M in club, ∀ G : Generic M B, Roster G κ := by
  have h : ∀ᶠ M in club, ∀ x : Name B, Own M x → ∀ G : Generic M B,
      In G x (ord B κ) ↔ ∃ i : Color κ, Has M i ∧ Same G x (checked B i) :=
    diagonal fun x => truth_ord _ _
  filter_upwards [h,diagonalS (fun i : Color κ => own (checked B i))] with M hm hi G
  refine ⟨hi,fun x hx => (hm x hx G).trans ?_⟩
  exact ⟨fun ⟨i,hi',e⟩ => ⟨⟨i,hi'⟩,e⟩,fun ⟨i,e⟩ => ⟨_,i.property,e⟩⟩

abbrev N := Color (ℵ₀ : Cardinal.{u})
abbrev RealSet (M : Hull.{u}) := Set (Trace M N.{u})
def bits (G : Generic M B) (x : Name B) : RealSet M :=
  {i | In G (checked B i.val) x}

theorem naturals : ∀ᶠ M in club.{u}, Nonempty (Trace M N ≃ ℕ) := by
  obtain ⟨d⟩ := Cardinal.denumerable_iff.mpr (mk_ord_toType (ℵ₀ : Cardinal.{u}))
  let _ := d
  filter_upwards [each (fun M i => Has M i) (fun i : N.{u} => has i)] with M hm
  exact ⟨(Equiv.subtypeUnivEquiv hm).trans (Denumerable.eqv N)⟩

def SeparatesReals (G : Generic M B) : Prop :=
  ∀ x : Name B, Own M x → In G x (Cantor B) →
  ∀ y : Name B, Own M y → In G y (Cantor B) → (Same G x y ↔ bits G x = bits G y)

theorem separates (he : Extensional G) (hp : FullPower G ℵ₀) (hr : Roster G ℵ₀) :
    SeparatesReals G := by
  obtain ⟨hC,hω,hp'⟩ := hp
  intro x hx hreal y hy hreal'
  constructor
  · intro e
    exact Set.ext fun _ => ⟨fun h => In.move h (reflexive _ _) e,
      fun h => In.move h (reflexive _ _) (Same.symm e)⟩
  intro hb
  apply (value_eq (hx := hx) (hy := hy)).mp
  apply he
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨w,hw⟩
  have aux (a b : Name B) (ha : Own M a) (h : In G a (Cantor B))
      (eq : bits G a = bits G b) (hw' : In G w a) : In G w b := by
    have hn := (hp' (value G a ha)).mp h (value G w hw) hw'
    obtain ⟨i,hi⟩ := (hr.2 w hw).mp hn
    have hx' : i ∈ bits G a := In.move hw' hi (reflexive _ _)
    rw [eq] at hx'
    exact In.move hx' (Same.symm hi) (reflexive _ _)
  exact ⟨aux x y hx hreal hb,aux y x hy hreal' hb.symm⟩

theorem finite_tuple [Fintype I] (X : I → Type u) :
    ∀ᶠ M in club, ∀ x : Tuple X, Has M x ↔ ∀ i, Has M (x i) := by
  classical
  rcases isEmpty_or_nonempty (Tuple X) with h|⟨⟨d⟩⟩
  · exact Eventually.of_forall fun _ x => isEmptyElim x
  have step (s : Finset I) : ∀ᶠ M in club, ∀ x : Tuple X, (∀ i ∈ s, Has M (x i)) →
      ∃ y : Tuple X, Has M y ∧ ∀ i ∈ s, y i = x i := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [has d] with M hd x _
      exact ⟨_,hd,by simp⟩
    | @insert i s _ ih =>
      have ht := diagonalS fun y : Tuple X => diagonalS fun z : X i => has (Function.update y i z)
      filter_upwards [ih,ht] with M h hm x hx
      obtain ⟨y,hy,he⟩ := h x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      refine ⟨_,hm y hy _ (hx i (Finset.mem_insert_self _ _)),fun j hj => ?_⟩
      by_cases e : j = i
      · subst j; exact Function.update_self _ _ _
      · rw [Function.update_of_ne e]
        exact he j ((Finset.mem_insert.mp hj).resolve_left e)
  have h := diagonalS fun x : Tuple X => each (fun M i => Has M (x i)) (fun i => has (x i))
  filter_upwards [step Finset.univ,h] with M hm hx x
  refine ⟨hx x,fun h' => ?_⟩
  obtain ⟨y,hy,he⟩ := hm x (fun i _ => h' i)
  exact (show y = x from funext fun i => he i (Finset.mem_univ _)) ▸ hy

theorem finite_input [Fintype I] :
    ∀ᶠ M in club, ∀ t : I → Color κ, (∀ i, Has M (t i)) → Own M (fun i => checked B (t i)) := by
  filter_upwards [finite_tuple (fun _ : I => Color κ),
    diagonalS (fun t : I → Color κ => own (fun i => checked B (t i)))] with M hm h t ht
  exact h t ((hm t).mpr ht)

theorem Generic.finite [Fintype I] (G : Generic M B) (f : I → B) (h : ∀ i, G.holds (f i)) :
    G.holds (⨅ i, f i) := by
  classical
  have aux (s : Finset I) : G.holds (s.inf f) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; exact G.top
    | @insert i s _ ih => rw [Finset.inf_insert]; exact G.meet (h i) ih
  exact G.mono (le_iInf fun i => Finset.inf_le (Finset.mem_univ i)) (aux Finset.univ)

theorem move_decodes [Fintype I] {D a b : Name B} {s t : I → Name B}
    (h : Decodes G D s a) (h' : ∀ i, Same G (s i) (t i)) (e : Same G a b) :
    Decodes G D t b := by
  have he : Same G (graph s) (graph t) := by
    unfold Same
    rw [graph_eq]
    exact G.finite _ h'
  exact In.move h (G.mono (pair_congr inf_le_left inf_le_right) (G.meet he e)) (reflexive G D)

end IU1794.Extension
end
