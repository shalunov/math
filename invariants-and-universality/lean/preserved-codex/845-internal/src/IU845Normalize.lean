import IU845Commute
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C coin z o Y q U τ σ ρ m : M}
variable {α : Type} {a b c d : (α → M) → M}

set_option maxHeartbeats 700000 in
theorem dEquinum (ha : Atom a) (hb : Atom b) :
    D (fun v => Equinum (a v) (b v)) := by
  unfold Equinum MapOn Graph InjectiveGraph Onto
  change D (fun v => ∃ f, ((∀ p, p ∈ₘ f → ∃ x y, x ∈ₘ a v ∧ y ∈ₘ b v ∧ OP x y p) ∧
    (∀ x, x ∈ₘ a v → ∃ y, At f x y ∧ ∀ t, At f x t → t = y)) ∧
    (∀ x y t, At f x t → At f y t → x = y) ∧ (∀ y, y ∈ₘ b v → ∃ x, At f x y))
  by_formula
  all_goals first | exact (atomLift (atomLift (atomLift (atomLift ha)))) | exact (atomLift (atomLift (atomLift (atomLift hb)))) | exact (atomLift (atomLift ha)) | exact (atomLift (atomLift hb))

theorem dMul (hw : Atom a) (hx : Atom b) (hy : Atom c) (hn : Atom d) :
    D (fun v => Mul (a v) (b v) (c v) (d v)) := by
  unfold Mul Product
  apply dAnd
  · exact dMem hn hw
  apply dEx
  apply dAnd
  · by_formula
    all_goals first | exact (atomLift (atomLift (atomLift (atomLift hx)))) | exact (atomLift (atomLift (atomLift (atomLift hy))))
  · exact dEquinum (atomVar _) (atomLift hn)

def ProductBelow (w p r t : M) :=
  ∃ a b i j k l x y s u, OP a b p ∧ OP i j r ∧ OP k l t ∧
    Mul w a i x ∧ Mul w b j y ∧ Mul w x l s ∧ Mul w k y u ∧ s ∈ₘ u

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem dProductBelow (hw : Atom a) (hp : Atom b) (hr : Atom c) (ht : Atom d) :
    D (fun v => ProductBelow (a v) (b v) (c v) (d v)) := by
  unfold ProductBelow
  repeat' first
    | apply dMul
    | apply dOP
    | apply dMem
    | apply dAnd
    | apply dEx
    | apply atomVar
  all_goals first | exact (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift hp)))))))))) | exact (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift hr)))))))))) | exact (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift ht)))))))))) | exact (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift hw))))))))))

/-- A cut for v/m. Away from the endpoints, p belongs if some larger
fraction q has q*r < t for some t in v, for each r in m. -/
def RatioMem (w o m v p : M) :=
  p ∈ₘ o ∧ (v = m ∨ ∃ q, q ∈ₘ o ∧ Less w p q ∧
    ∀ r, r ∈ₘ m → ∃ t, t ∈ₘ v ∧ ProductBelow w q r t)

set_option maxHeartbeats 800000 in
theorem dSmaller (hw : Atom a) (hp : Atom b) (hq : Atom c) :
    D (fun v => Less (a v) (b v) (c v)) := by
  unfold Less Below Smaller
  repeat' first
    | apply dMul
    | apply dOP
    | apply dMem
    | apply dAnd
    | apply dEx
    | apply atomVar
  all_goals first | exact (atomLift (atomLift hq)) | exact (atomLift (atomLift (atomLift (atomLift hp)))) | exact (atomLift (atomLift (atomLift (atomLift (atomLift (atomLift hw))))))

def Ratio (w o m v b : M) := ∀ p, p ∈ₘ b ↔ RatioMem w o m v p

set_option maxHeartbeats 800000 in
theorem dRatioMem (w o m : M) (hv : Atom a) (hp : Atom b) :
    D (fun v => RatioMem w o m (a v) (b v)) := by
  unfold RatioMem
  repeat' first
    | assumption
    | apply dProductBelow
    | apply dSmaller
    | apply dMem
    | apply dEq
    | apply dAnd
    | apply dOr
    | apply dImp
    | apply dEx
    | apply dAll
    | apply atomParam
    | apply atomVar
    | apply atomLift
  all_goals first | exact (atomLift (atomLift (atomLift hv)))

theorem ZF.ratioGraph (Z : ZF M) (w C o m ρ : M) (h : FiniteLaw w ρ (Borel w C)) :
    ∃ f, Graph f (Borel w C) (fun b => Sub b o) ∧
      ∀ A v b, At ρ A v → (At f A b ↔ Ratio w o m v b) := by
  obtain ⟨p,hp⟩ := Z.power C
  let Q (A : M) := ∃ v, At ρ A v
  obtain ⟨X,hx⟩ := Z.sep p Q (by
    change D (fun a : Fin 1 → M => ∃ v, At ρ (a 0) v)
    by_formula)
  have ex : ∀ A, A ∈ₘ X ↔ Borel w C A := by
    intro A
    rw [hx A]
    exact ⟨fun ⟨_,_,a⟩ => (h.1.pair a).1,fun b => ⟨(hp A).mpr b.1,h.1.get b⟩⟩
  let P (A b : M) := ∃ v, At ρ A v ∧ Ratio w o m v b
  have dp : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P Ratio
    apply dEx
    apply dAnd
    · by_formula
    apply dAll
    apply dIff
    · by_formula
    · exact dRatioMem w o m (atomVar (Sum.inl (Sum.inr 0) : (Fin 2 ⊕ Fin 1) ⊕ Fin 1)) (atomVar (Sum.inr 0))
  have tot : ∀ A, A ∈ₘ X → ∃! b, P A b := by
    intro A ax
    obtain ⟨v,av⟩ := h.1.get ((ex A).mp ax)
    obtain ⟨b,hb⟩ := Z.sep o (fun p => v = m ∨ ∃ q, q ∈ₘ o ∧ Less w p q ∧
        ∀ r, r ∈ₘ m → ∃ t, t ∈ₘ v ∧ ProductBelow w q r t) (by
      change D (fun a : Fin 1 → M => v = m ∨ ∃ q, q ∈ₘ o ∧ Less w (a 0) q ∧
        ∀ r, r ∈ₘ m → ∃ t, t ∈ₘ v ∧ ProductBelow w q r t)
      repeat' first
        | apply dProductBelow
        | apply dSmaller
        | apply dMem
        | apply dEq
        | apply dAnd
        | apply dOr
        | apply dImp
        | apply dEx
        | apply dAll
        | apply atomParam
        | apply atomVar)
    refine ⟨b,⟨v,av,hb⟩,?_⟩
    rintro c ⟨u',au,e⟩
    rw [h.1.uniq au av] at e
    exact Z.ext _ _ fun t => (e t).trans (hb t).symm
  have ran : ∀ A, A ∈ₘ X → ∀ b, P A b → Sub b o := by
    rintro _ _ b ⟨_,_,e⟩ t ht
    exact ((e t).mp ht).1
  obtain ⟨f,g,e⟩ := Z.formGraph X P (fun b => Sub b o) dp tot ran
  have dom : (fun a => a ∈ₘ X) = Borel w C := funext fun a => propext (ex a)
  rw [dom] at g
  refine ⟨f,g,?_⟩
  intro A v b av
  rw [e A ((ex A).mpr (h.1.pair av).1)]
  exact ⟨fun ⟨u',au,r⟩ => h.1.uniq au av ▸ r,fun r => ⟨v,av,r⟩⟩


theorem normalized_preimages (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ) (rep : Represents w C Y q ρ σ)
    (total : At σ Y m) (ne : m ≠ z)
    (dom : ∀ A a b, Sub A Y → At σ A a → At τ A b → Sub a b) :
    ∃ f, Graph f (Borel w C) (fun b => Sub b o) ∧ (At ρ C m ∧ At f C o) ∧
      (∀ A v b, At ρ A v → (At f A b ↔ Ratio w o m v b)) ∧
      ∀ A, Sub A Y → ∃ S v, Pre C q A S ∧ Completed w C f S v ∧ At τ A v := by
  obtain ⟨f,g,e⟩ := Z.ratioGraph w C o m ρ rep.1
  have top : Ratio w o m m o := fun _ => ⟨fun h => ⟨h,.inl rfl⟩,And.left⟩
  have hz := s.2.2.2.1
  have nz : ¬ EmptySet m := fun em => ne (Z.emptyEq em hz)
  have bot : Ratio w o m z z := by
    intro p
    refine ⟨fun h => (hz p h).elim,?_⟩
    rintro ⟨_,eq|⟨_,_,_,h⟩⟩
    · exact (ne eq.symm).elim
    · apply False.elim
      apply nz
      intro r rm
      obtain ⟨t,tz,_⟩ := h r rm
      exact hz t tz
  refine ⟨f,g,?_,e,?_⟩
  · obtain ⟨S,v,pre,⟨_,_,B,_,b,_,sb,_,bv⟩,yv⟩ := rep.2.2 Y (fun _ h => h)
    have cb : Sub C B := by
      intro t tc
      have map := s.2.2.2.2.2.2.1
      obtain ⟨y,ty⟩ := Graph.get map tc
      exact sb t ((pre t).mpr ⟨tc,y,ty,(Graph.pair map ty).2⟩)
    rw [Z.same b.1 cb,rep.2.1.1.uniq yv total] at bv
    exact ⟨bv,(e C m o bv).mpr top⟩
  · intro A ay
    obtain ⟨S,v,pre,⟨sc,B,D,b,d,bs,sd,bv,dv⟩,av⟩ := rep.2.2 A ay
    rcases dominated_values Z s hu ind rep.2.1 total dom A v av with ⟨au,rfl⟩|⟨au,rfl⟩
    · exact ⟨S,o,pre,⟨sc,B,D,b,d,bs,sd,(e B _ o bv).mpr top,(e D _ o dv).mpr top⟩,
        (ind.atOne (s.distinct Z) ay).mpr au⟩
    · exact ⟨S,v,pre,⟨sc,B,D,b,d,bs,sd,(e B _ v bv).mpr bot,(e D _ v dv).mpr bot⟩,
        (ind.atZero (s.distinct Z) ay).mpr au⟩

/-- Outstanding analytic work on a concrete quotient of real cuts. -/
def RatioLawGoal (M : Type u) [L.Structure M] : Prop :=
  ZF M → ∀ w C coin z o Y q ρ m f : M, Scope w C coin z o Y q →
    FiniteLaw w ρ (Borel w C) → At ρ C m → m ≠ z →
    Graph f (Borel w C) (fun b => Sub b o) →
    (∀ A v b, At ρ A v → (At f A b ↔ Ratio w o m v b)) →
    FiniteLaw w f (Borel w C)

/-- Outstanding completed-product null-section interchange on two real
spaces. No quotient space appears as a factor of this product. -/
def NullSwapGoal (M : Type u) [L.Structure M] : Prop :=
  ZF M → ∀ w C coin z o Y q ρ K : M, Scope w C coin z o Y q →
    Probability w o C ρ (Borel w C) → Relation C C K →
    (∀ r, r ∈ₘ C → Null w C ρ z (fun t => At K r t)) →
    Null w C ρ z (fun t => ¬ Null w C coin z (fun r => At K r t))

end IU845
