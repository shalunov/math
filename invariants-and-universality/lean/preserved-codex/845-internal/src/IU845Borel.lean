import IU845Game
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C z coin o Y q A B v u' p : M}

theorem ZF.setSequence (Z : ZF M) (w : M) (P : M → M → Prop) (R : M → Prop)
    (dp : D (fun v : Fin 2 → M => P (v 0) (v 1)))
    (exists' : ∀ i, i ∈ₘ w → ∃ A, R A ∧ ∀ t, t ∈ₘ A ↔ P i t) :
    ∃ f, Graph f (fun i => i ∈ₘ w) R ∧
      ∀ i A, At f i A → ∀ t, t ∈ₘ A ↔ P i t := by
  let Q (i A : M) := ∀ t, t ∈ₘ A ↔ P i t
  have dq : D (fun v : Fin 2 → M => Q (v 0) (v 1)) := by
    unfold Q
    apply dAll
    apply dIff
    · by_formula
    exact Set.Definable.preimage_comp
      (![Sum.inl 0,Sum.inr 0] : Fin 2 → Fin 2 ⊕ Fin 1) dp
  have total : ∀ i, i ∈ₘ w → ∃! A, Q i A := by
    intro i iw
    obtain ⟨A,_,h⟩ := exists' i iw
    exact ⟨A,h,fun B e => Z.ext B A fun t => (e t).trans (h t).symm⟩
  have ran : ∀ i, i ∈ₘ w → ∀ A, Q i A → R A := by
    intro i iw A h
    obtain ⟨B,b,e⟩ := exists' i iw
    exact Z.ext B A (fun t => (e t).trans (h t).symm) ▸ b
  obtain ⟨f,g,e⟩ := Z.formGraph w Q R dq total ran
  exact ⟨f,g,fun i A h => (e i (g.pair h).1 A).mp h⟩

theorem ZF.borelSome (Z : ZF M) (w C : M) (P : M → M → Prop)
    (dp : D (fun v : Fin 2 → M => P (v 0) (v 1)))
    (ex : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ t, t ∈ₘ A ↔ P i t) :
    ∃ B, Borel w C B ∧ ∀ t, t ∈ₘ B ↔ ∃ i, i ∈ₘ w ∧ P i t := by
  obtain ⟨f,g,e⟩ := Z.setSequence w P (Borel w C) dp ex
  obtain ⟨p,hp⟩ := Z.sep C (fun t => ∃ i A, At f i A ∧ t ∈ₘ A) (by
    change D (fun v : Fin 1 → M => ∃ i A, At f i A ∧ v 0 ∈ₘ A)
    by_formula)
  have eq (t : M) : t ∈ₘ p ↔ ∃ i A, At f i A ∧ t ∈ₘ A := by
    rw [hp t]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,ia,ta⟩ := h
    exact (g.pair ia).2.1 t ta
  refine ⟨p,⟨fun t h => ((hp t).mp h).1,?_⟩,?_⟩
  · intro S hs gen
    apply hs.2.2.2 f p _ eq
    refine ⟨?_,g.2⟩
    intro r hr
    obtain ⟨i,A,iw,b,h⟩ := g.1 r hr
    exact ⟨i,A,iw,b.2 S hs gen,h⟩
  · intro t
    rw [eq t]
    constructor
    · rintro ⟨i,A,ia,ta⟩
      exact ⟨i,(g.pair ia).1,(e i A ia t).mp ta⟩
    · rintro ⟨i,iw,h⟩
      obtain ⟨A,ia⟩ := g.get iw
      exact ⟨i,A,ia,(e i A ia t).mpr h⟩

theorem borelBase (w C : M) : Borel w C C :=
  ⟨fun _ h => h,fun _ s _ => s.2.1⟩

theorem ZF.borelAll (Z : ZF M) (hw : Omega w) (C : M) (P : M → M → Prop)
    (dp : D (fun v : Fin 2 → M => P (v 0) (v 1)))
    (ex : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ t, t ∈ₘ A ↔ P i t) :
    ∃ B, Borel w C B ∧ ∀ t, t ∈ₘ B ↔ t ∈ₘ C ∧ ∀ i, i ∈ₘ w → P i t := by
  let Q (i t : M) := t ∈ₘ C ∧ ¬ P i t
  have de : D (fun v : Fin 2 → M => Q (v 0) (v 1)) :=
    dAnd (dMem (atomVar 1) (atomParam C)) (dNot dp)
  have ee : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ t, t ∈ₘ A ↔ Q i t := by
    intro i iw
    obtain ⟨A,a,h⟩ := ex i iw
    obtain ⟨B,b⟩ := Z.hasDiff C A
    exact ⟨B,Borel.diff hw (borelBase w C) a Z b,fun t =>
      (b t).trans (and_congr_right fun _ => not_congr (h t))⟩
  obtain ⟨B,b,h⟩ := Z.borelSome w C Q de ee
  obtain ⟨T,e⟩ := Z.hasDiff C B
  refine ⟨T,Borel.diff hw (borelBase w C) b Z e,?_⟩
  intro t
  rw [e t,h t]
  exact and_congr_right fun tc => ⟨fun n i iw => Classical.byContradiction
    fun u => n ⟨i,iw,tc,u⟩,fun all ⟨i,iw,_,u⟩ => u (all i iw)⟩

theorem FiniteLaw.mono (h : FiniteLaw w coin (Borel w C)) (Z : ZF M) (hw : Omega w)
    (a : At coin A v) (b : At coin B u') (ab : Sub A B) : Sub v u' := by
  obtain ⟨X,hx⟩ := Z.hasDiff B A
  obtain ⟨c,xc⟩ := h.1.get (Borel.diff hw (h.1.pair b).1 (h.1.pair a).1 Z hx)
  have dis : Disjoint A X := fun i ia ix => ((hx i).mp ix).2 ia
  have uni : Union A X B := by
    intro i
    rw [hx i]
    exact ⟨fun ib => (Classical.em (i ∈ₘ A)).imp_right fun n => ⟨ib,n⟩,
      fun e => e.elim (ab i) And.left⟩
  rcases h.2.2.1 A X B v c u' dis uni a xc b with ⟨e,_⟩|⟨_,rfl⟩|⟨_,_,_,le,_⟩
  · exact fun i iv => (e i iv).elim
  · exact fun _ iv => iv
  · exact le

theorem UnitCut.positive (h : UnitCut w v) (n : ¬ EmptySet v) :
    ∃ p, p ∈ₘ v ∧ Frac w p ∧ ∃ a b, OP a b p ∧ ¬ EmptySet a := by
  obtain ⟨r,e⟩ := Classical.not_forall.mp n
  have rv := Classical.byContradiction e
  obtain ⟨p,pv,a,b,op,i,j,_,l,t,_,⟨_,T,prod,f,pf,_,onto⟩,lt⟩ :=
    (h.2 r (h.1 r rv)).mp rv
  refine ⟨p,pv,h.1 p pv,a,b,op,?_⟩
  intro empty
  obtain ⟨x,fx⟩ := onto l lt
  obtain ⟨u,_,ua,_⟩ := (prod x).mp (Graph.pair pf fx).1
  exact empty u ua

theorem zero_of_small (s : Scope w C coin z o Y q) (Z : ZF M)
    (a : At coin A v)
    (small : ∀ p, Frac w p → (∃ i j, OP i j p ∧ ¬ EmptySet i) → ¬ p ∈ₘ v) :
    At coin A z := by
  have e : EmptySet v := by
    by_contra n
    obtain ⟨p,pv,hp,h⟩ := (s.2.2.2.2.2.1.1.1.1.pair a).2.positive n
    exact small p hp h pv
  exact Z.emptyEq e s.2.2.2.1 ▸ a
end IU845
