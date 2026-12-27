import GenericCompletion1796

/-! Interpret all the clauses of the preserved graph predicate on local
names. Joins, meets and implications use the generic donor's truth lemmas. -/
noncomputable section
namespace IU1796.Groups
open Filter EastonBV EastonBV.Name IU1794.Extension FixedCardinal.SectionHost
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}
variable (A D : WTests.{u}) (F : W.{u})

def valueOf : C.{u} :=
  (⨅ x, mem x A.carrier ⇨ ⨆ y, edge A D F x y) ⊓
  (⨅ x, ⨅ y, ⨅ z, (edge A D F x y ⊓ edge A D F x z) ⇨ beq y z) ⊓
  edge A D F A.unit D.unit ⊓
  (⨅ x, ⨅ y, ⨅ v, ⨅ w, (edge A D F x y ⊓ edge A D F v w) ⇨
    edge A D F (A.prod x v) (D.prod y w)) ⊓
  (⨅ i, ⨆ j, ⨅ x, ⨅ y, (edge A D F x y ⊓ mem x (A.U j)) ⇨ mem y (D.U i)) ⊓
  (⨅ i, ⨆ j, ⨅ x, ⨅ y, (edge A D F x y ⊓ mem y (D.U j)) ⇨ mem x (A.U i))

theorem value_iff (b : C.{u}) : b ≤ valueOf A D F ↔ Morph b A D F := by
  simp only [valueOf,le_inf_iff,le_iInf_iff,le_himp_iff,← inf_assoc]
  exact ⟨fun ⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,g⟩ => ⟨a,c,d,e,f,g⟩,
    fun t => ⟨⟨⟨⟨⟨t.total,t.unique⟩,t.unit⟩,t.prod⟩,t.continuous⟩,t.reflects⟩⟩

def Valid (G : Generic M C.{u}) (A D : WTests.{u}) (F : W.{u}) : Prop :=
  (((( (∀ x, Own M x → In G x A.carrier → ∃ y, Own M y ∧ G.holds (edge A D F x y)) ∧
  (∀ x, Own M x → ∀ y, Own M y → ∀ z, Own M z →
    G.holds (edge A D F x y) ∧ G.holds (edge A D F x z) → Same G y z)) ∧
  G.holds (edge A D F A.unit D.unit)) ∧
  (∀ x, Own M x → ∀ y, Own M y → ∀ v, Own M v → ∀ w, Own M w →
    G.holds (edge A D F x y) ∧ G.holds (edge A D F v w) →
    G.holds (edge A D F (A.prod x v) (D.prod y w)))) ∧
  (∀ i, Has M i → ∃ j, Has M j ∧ ∀ x, Own M x → ∀ y, Own M y →
    G.holds (edge A D F x y) ∧ In G x (A.U j) → In G y (D.U i))) ∧
  (∀ i, Has M i → ∃ j, Has M j ∧ ∀ x, Own M x → ∀ y, Own M y →
    G.holds (edge A D F x y) ∧ In G y (D.U j) → In G x (A.U i))

theorem valid : Truth (valueOf A D F) (fun _ G => Valid G A D F) := by
  let e := fun x y => Truth.atom (edge A D F x y)
  exact (((((Truth.all fun x => (Truth.atom (mem x A.carrier)).imp
    (Truth.some fun y => e x y)).and
    (Truth.all fun x => Truth.all fun y => Truth.all fun z =>
      ((e x y).and (e x z)).imp (Truth.atom (beq y z)))).and
    (e A.unit D.unit)).and
    (Truth.all fun x => Truth.all fun y => Truth.all fun v => Truth.all fun w =>
      ((e x y).and (e v w)).imp (e (A.prod x v) (D.prod y w)))).and
    (Truth.allS fun i => Truth.someS fun j => Truth.all fun x => Truth.all fun y =>
      ((e x y).and (Truth.atom (mem x (A.U j)))).imp (Truth.atom (mem y (D.U i))))).and
    (Truth.allS fun i => Truth.someS fun j => Truth.all fun x => Truth.all fun y =>
      ((e x y).and (Truth.atom (mem y (D.U j)))).imp (Truth.atom (mem x (A.U i))))

def Into (G : Generic M C.{u}) (D A : WTests.{u}) : Prop :=
  ∃ F : W.{u}, Own M F ∧ Valid G A D F ∧
    ∀ x, Own M x → ∀ y, Own M y → ∀ z, Own M z →
      G.holds (edge A D F x z) → G.holds (edge A D F y z) → Same G x y

theorem covered (h : Embeds D A) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, Into G D A := by
  obtain ⟨F,hf,hi⟩ := h
  filter_upwards [own F,(valid A D F).yes (top_unique ((value_iff A D F _).mpr hf))]
    with M o e G
  exact ⟨F,o,e G,fun x _ y _ z _ a b => G.mono (hi x y z) (G.meet a b)⟩

theorem missed (h : ∀ (b : C.{u}) F, Morph b A D F → b = ⊥) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ¬Into G D A := by
  have e (F : W.{u}) := (valid A D F).no
    (h _ _ ((value_iff A D F _).mp le_rfl))
  filter_upwards [diagonal e] with M k G
  rintro ⟨F,hF,g,_⟩
  exact k F hF G g

end IU1796.Groups
