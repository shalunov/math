import IU841Definable

/-! Internal finite-resolution maximization. Only countable choice of
real-coded tests is used, and its predicate has an explicit formula. -/
open FirstOrder
namespace IU841.Data

universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L T : M}

theorem ZF.natInd (h : d.ZF) (A : M → Prop)
    (hd : (Set.univ : Set M).Definable₁ Language.graph {i | A i})
    (hz : A d.z) (hs : ∀ i j, d.N i → sc i j → A i → A j) :
    ∀ i, d.N i → A i := by
  obtain ⟨a,ha⟩ := h.separation _ hd d.w
  have hind : d.indSet a := by
    refine ⟨(ha _).mpr ⟨h.inductiveNat.1,hz⟩,?_⟩
    intro i hi
    obtain ⟨hi',hi''⟩ := (ha i).mp hi
    obtain ⟨j,hj,hj'⟩ := h.inductiveNat.2 _ hi'
    exact ⟨j,hj,(ha _).mpr ⟨hj',hs i j hi' hj hi''⟩⟩
  exact fun i hi => ((ha _).mp (h.leastNat a hind i hi)).2

theorem ZF.transitiveNat (h : d.ZF) : ∀ i, d.N i → ∀ a, E a i → sub a i := by
  apply h.natInd (fun i => ∀ a, E a i → sub a i)
  · change Form.P (fun v : Fin 1 → M => ∀ a, E a (v 0) → sub a (v 0))
    apply Form.all
    exact Form.imp (Form.mem (Form.varAt _) (Form.varAt _))
      (Form.subDef (Form.varAt _) (Form.varAt _))
  · intro a ha
    exact ((h.empty a).mp ha).elim
  · intro i j _ hsc ih a ha t ht
    apply (hsc _).mpr
    rcases (hsc _).mp ha with hi | rfl
    · exact .inl (ih _ hi t ht)
    · exact .inl ht

theorem ZF.zeroOrSucc (h : d.ZF) : ∀ i, d.N i → i = d.z ∨ ∃ j, d.N j ∧ sc j i := by
  apply h.natInd (fun i => i = d.z ∨ ∃ j, d.N j ∧ sc j i)
  · change Form.P (fun v : Fin 1 → M => v 0 = d.z ∨ ∃ j, d.N j ∧ sc j (v 0))
    apply Form.either (Form.equal (Form.varAt _) (Form.param _))
    apply Form.ex
    exact Form.both (Form.mem (Form.varAt _) (Form.param _))
      (Form.scDef (Form.varAt _) (Form.varAt _))
  · exact .inl rfl
  · exact fun i _ hi hj _ => .inr ⟨i,hi,hj⟩

theorem ZF.finiteMaximum (h : d.ZF) {A b : M}
    (ha : sub A d.w) (hne : ∃ i, E i A)
    (hb : d.N b) (hu : ∀ i, E i A → sub i b) :
    ∃ m, E m A ∧ ∀ i, E i A → sub i m := by
  have hd : (Set.univ : Set M).Definable₁ Language.graph
      {m | ∀ i, E i A → sub i m} := by
    change Form.P (fun v : Fin 1 → M => ∀ i, E i A → sub i (v 0))
    apply Form.all
    exact Form.imp (Form.mem (Form.varAt _) (Form.param _))
      (Form.subDef (Form.varAt _) (Form.varAt _))
  obtain ⟨B,hB⟩ := h.separation _ hd d.w
  obtain ⟨m,hm,hmin⟩ := h.foundation B ⟨b,(hB _).mpr ⟨hb,hu⟩⟩
  obtain ⟨hn,hub⟩ := (hB _).mp hm
  change ∀ i, E i A → sub i m at hub
  refine ⟨m,?_,hub⟩
  rcases h.zeroOrSucc m hn with he | ⟨p,hp,hsc⟩
  · obtain ⟨i,hi⟩ := hne
    have eq : i = m := h.ext _ _ fun j =>
      ⟨hub i hi j,fun hj => ((h.empty j).mp (he ▸ hj)).elim⟩
    exact eq ▸ hi
  · by_contra ne
    apply hmin p ((hsc _).mpr (.inr rfl))
    apply (hB _).mpr
    refine ⟨hp,?_⟩
    intro i hi j hj
    rcases (hsc j).mp (hub i hi j hj) with h' | he
    · exact h'
    · subst j
      have eq : m = i := by
        apply h.ext
        intro t
        refine ⟨?_,hub _ hi t⟩
        intro ht
        rcases (hsc t).mp ht with ht' | rfl
        · exact h.transitiveNat i (ha _ hi) p hj t ht'
        · exact hj
      exact (ne (eq.symm ▸ hi)).elim

def digit (d : Data M) (L K i x : M) :=
  ∃ V v, d.test L V ∧ d.score L K V v ∧ ap v i x

def bestDigit (d : Data M) (L K i V : M) :=
  ∃ v a, d.score L K V v ∧ ap v i a ∧ ∀ x, d.digit L K i x → sub x a

theorem digitDef {α : Type} {x y : (α → M) → M}
    (d : Data M) (L K : M) (hx : Form.V x) (hy : Form.V y) :
    Form.P (fun v => d.digit L K (x v) (y v)) := by
  unfold digit
  apply Form.ex
  apply Form.ex
  exact Form.both (Form.testDef d L (Form.varAt _))
    (Form.both (Form.scoreDef d L K (Form.varAt _) (Form.varAt _))
      (Form.apDef (Form.varAt _) (Form.liftV (Form.liftV hx)) (Form.liftV (Form.liftV hy))))

theorem bestDef (d : Data M) (L K : M) :
    (Set.univ : Set M).Definable₂ Language.graph
      {a | d.bestDigit L K a.1 a.2} := by
  change Form.P (fun v : Fin 2 → M => d.bestDigit L K (v 0) (v 1))
  unfold bestDigit
  apply Form.ex
  apply Form.ex
  apply Form.both (Form.scoreDef d L K (Form.varAt _) (Form.varAt _))
  apply Form.both (Form.apDef (Form.varAt _) (Form.varAt _) (Form.varAt _))
  apply Form.all
  exact Form.imp (digitDef _ _ _ (Form.varAt _) (Form.varAt _))
    (Form.subDef (Form.varAt _) (Form.varAt _))

/-- A protected countable choice input for *definable* families of
test codes only. Witnesses are required to form a graph in the model. -/
def chooseCodes (d : Data M) (L : M) :=
  ∀ P : Set (M × M), (Set.univ : Set M).Definable₂ Language.graph P →
    (∀ i, d.N i → ∃ V, d.test L V ∧ (i,V) ∈ P) →
    ∃ f, fn d.N (d.test L) f ∧ ∀ i V, ap f i V → (i,V) ∈ P

theorem Inputs.emptyTest (h : d.Inputs K) (hl : d.fair L)
    (epsilons : ∀ i, d.N i → ∃ v, d.eps i v) : ∃ U, d.test L U := by
  obtain ⟨u,hu⟩ := h.zf.pairing d.z d.z
  obtain ⟨f,hr,hf⟩ := h.zf.graphSet (A := d.w) (B := u)
    (fun i a => d.N i ∧ a = d.z)
    (fun hx hy => Form.both (Form.mem hx (Form.param _))
      (Form.equal hy (Form.param _)))
    (fun _ _ hh => ⟨hh.1,(hu _).mpr (.inl hh.2)⟩)
  have h0 : rel d.word d.word d.z := fun _ p => ((h.zf.empty _).mp p).elim
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,a,hi,_,hop⟩ := hr p hp
    have he := ((hf i a).mp ⟨p,hp,hop⟩).2
    exact ⟨i,a,hi,he.symm ▸ h0,hop⟩
  · intro i hi
    exact ⟨d.z,⟨h0,(hf _ _).mpr ⟨hi,rfl⟩⟩,fun a ha => ((hf _ _).mp ha.2).2⟩
  · intro i a y ha _ _
    obtain ⟨hi,he⟩ := (hf i a).mp ha
    subst a
    obtain ⟨v,hv⟩ := epsilons i hi
    refine ⟨d.O,v,⟨d.z,?_,hl.1.1.2.1⟩,hv,?_⟩
    · intro t
      refine ⟨fun ht => ((h.zf.empty _).mp ht).elim,?_⟩
      rintro ⟨_,_,_,⟨p,hp,_⟩,_⟩
      exact ((h.zf.empty p).mp hp).elim
    · intro j x z hx _ t ht
      have he' := apUnique h.zero.1 hx (h.zeroDigits j (apTyped h.zero.1.1 hx).1)
      exact ((h.zf.empty _).mp (he' ▸ ht)).elim

theorem internalApproximants (h : d.Inputs K) (hl : d.fair L)
    (a : d.TapeAnalysis L K) (cc : d.chooseCodes L)
    (epsilons : ∀ i, d.N i → ∃ v, d.eps i v)
    (unitBound : ∀ H v, d.event H → d.row L K H v → le v d.I) :
    d.digitChoice L K := by
  obtain ⟨U,hu⟩ := h.emptyTest hl epsilons
  obtain ⟨u,hu'⟩ := scoreExists h a U
  have family : ∀ i, d.N i → ∃ V, d.test L V ∧ d.bestDigit L K i V := by
    intro i hi
    have hd : (Set.univ : Set M).Definable₁ Language.graph
        {x | d.digit L K i x} :=
      digitDef d L K (Form.param i) (Form.varAt (0 : Fin 1))
    obtain ⟨A,hA⟩ := h.zf.separation _ hd d.w
    obtain ⟨x,⟨hx,hx'⟩,_⟩ := (integralNum hu').1.2 i hi
    obtain ⟨b,⟨hb,hb'⟩,_⟩ := h.unitCode.1.1.2 i hi
    have bounded : ∀ x, E x A → sub x b := by
      intro t ht
      obtain ⟨_,V,v,_,hs,hv⟩ := (hA t).mp ht
      obtain ⟨H,hH,_,hr⟩ := h.eventIntegral L V K v hs
      exact unitBound _ _ hH hr i t b hv hb'
    obtain ⟨m,hm,hm'⟩ := h.zf.finiteMaximum (A := A) (fun t ht => ((hA t).mp ht).1)
      ⟨x,(hA _).mpr ⟨hx,U,u,hu,hu',hx'⟩⟩ hb bounded
    obtain ⟨_,V,v,hv,hs,hv'⟩ := (hA m).mp hm
    refine ⟨V,hv,v,m,hs,hv',?_⟩
    rintro t ⟨T,w,ht,hw,ht'⟩
    exact hm' t ((hA _).mpr ⟨(apTyped (integralNum hw).1.1 ht').2,T,w,ht,hw,ht'⟩)
  obtain ⟨f,hf,hf'⟩ := cc _ (bestDef d L K) family
  refine ⟨f,hf,?_⟩
  intro i hi V v x hv hs hx
  obtain ⟨T,⟨_,ht⟩,_⟩ := hf.2 i hi
  obtain ⟨w,y,hw,hy,hmax⟩ := hf' i T ht
  exact ⟨T,w,y,ht,hw,hy,hmax x ⟨V,v,hv,hs,hx⟩⟩

/-- This is the exact remaining *conditional* telescope. It is not the
original theorem. In particular `pr` cannot be obtained by using the
ambient raw-law comparison and the ambient sparse and lottery games. -/
theorem remaining (h : d.Inputs K) (hl : d.fair L)
    (tape : d.TapeAnalysis L K) (cc : d.chooseCodes L)
    (epsilons : ∀ i, d.N i → ∃ v, d.eps i v)
    (unitBound : ∀ H v, d.event H → d.row L K H v → le v d.I)
    (budgets : ∃ J, d.shift J ∧ d.geometric L J)
    (split : ∃ p r, d.evenOdd p r)
    (coordinate : ∀ p r, d.evenOdd p r → ∀ g, g = p ∨ g = r → ∃ W, d.openMap L g W)
    (i : d.Integration L) (a : d.SquareAnalysis L) (f : d.FiniteOps)
    (reg : d.Regularity) (n : d.Numeric) (p : d.Addition)
    (pr : d.Protected L) : d.conclusion K := by
  have codes : d.CodeBasis L K :=
    ⟨internalApproximants h hl tape cc epsilons unitBound,budgets,split,coordinate⟩
  exact assemble h hl tape (codes.operations h) i a f reg n p pr

end IU841.Data
