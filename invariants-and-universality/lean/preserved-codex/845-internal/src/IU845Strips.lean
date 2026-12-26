import IU845Prices
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C z o Y q μ ρ p K T t : M}

/-- A relation assembled from rectangles B × A. The A sets partition
the second tape space. Costs are internal partial sums, bounded by T.
Each increment must dominate all products of lower approximants. -/
def Strips (w C z μ ρ K T : M) :=
  Relation C C K ∧ ∃ a b bill,
    BorelSequence w C a ∧ BorelSequence w C b ∧ PairwiseDisjoint a ∧ SeqUnion a C ∧
    (∀ i A B, At a i A → At b i B → ∀ t, t ∈ₘ A →
      ∀ r, r ∈ₘ B ↔ r ∈ₘ C ∧ At K r t) ∧
    Graph bill (fun i => i ∈ₘ w) (UnitCut w) ∧ At bill z z ∧
    (∀ i v, At bill i v → Sub v T) ∧
    ∀ i j A B x y u v, Succ i j → At a i A → At b i B →
      At ρ A x → At μ B y → At bill i u → At bill j v →
      ∃ d, UnitCut w d ∧ CutSum w u d v ∧ ∀ p, p ∈ₘ y → Priced w p x d

def High (C μ K p t : M) :=
  ∃ B y, (∀ r, r ∈ₘ B ↔ r ∈ₘ C ∧ At K r t) ∧ At μ B y ∧ p ∈ₘ y

theorem Strips.sectionSet (h : Strips w C z μ ρ K T) (tc : t ∈ₘ C) :
    ∃ B, Borel w C B ∧ ∀ r, r ∈ₘ B ↔ r ∈ₘ C ∧ At K r t := by
  obtain ⟨_,a,b,_,ga,gb,_,u,piece,_⟩ := h
  obtain ⟨i,A,ia,ta⟩ := (u t).mp tc
  obtain ⟨B,ib⟩ := Graph.get gb (Graph.pair ga ia).1
  exact ⟨B,(Graph.pair gb ib).2,piece i A B ia ib t ta⟩

theorem Strips.bound (h : Strips w C z μ ρ K T) (Z : ZF M)
    (s : Scope w C μ z o Y q) (law : FiniteLaw w ρ (Borel w C)) (fp : Frac w p) :
    ∃ D v, At ρ D v ∧ Priced w p v T ∧ ∀ t, t ∈ₘ D ↔ t ∈ₘ C ∧ High C μ K p t := by
  have coin := s.2.2.2.2.2.1.1.1
  obtain ⟨_,a,b,bill,ga,gb,dis,u,piece,gr,_,le,step⟩ := h
  let R (i t : M) := ∃ A B y, At a i A ∧ At b i B ∧ At μ B y ∧ p ∈ₘ y ∧ t ∈ₘ A
  have d : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by
    unfold R
    by_formula
  have test {i A B y : M} (ia : At a i A) (ib : At b i B) (by' : At μ B y) (t : M) :
      R i t ↔ p ∈ₘ y ∧ t ∈ₘ A := by
    refine ⟨?_,fun h => ⟨A,B,y,ia,ib,by',h⟩⟩
    rintro ⟨A',B',y',ia',ib',by'',py,ta⟩
    rw [Graph.uniq gb ib' ib] at by''
    exact ⟨coin.1.uniq by'' by' ▸ py,Graph.uniq ga ia' ia ▸ ta⟩
  have ex : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ t, t ∈ₘ A ↔ R i t := by
    intro i iw
    obtain ⟨A,ia⟩ := Graph.get ga iw
    obtain ⟨B,ib⟩ := Graph.get gb iw
    obtain ⟨y,by'⟩ := coin.1.get (Graph.pair gb ib).2
    by_cases py : p ∈ₘ y
    · exact ⟨A,(Graph.pair ga ia).2,fun t =>
        (and_iff_right py).symm.trans (test ia ib by' t).symm⟩
    · exact ⟨z,(scopeEmptyValue Z s).1,fun t => iff_of_false (s.2.2.2.1 t)
        fun e => py ((test ia ib by' t).mp e).1⟩
  obtain ⟨f,g,e⟩ := Z.setSequence w R (Borel w C) d ex
  have pair : PairwiseDisjoint f := by
    intro i j A B ne ia jb t ta tb
    obtain ⟨U,_,_,iu,_,_,_,tu⟩ := (e _ _ ia t).mp ta
    obtain ⟨V,_,_,jv,_,_,_,tv⟩ := (e _ _ jb t).mp tb
    exact dis i j U V ne iu jv t tu tv
  have inc : ∀ i j S v r t, Succ i j → At f i S → At ρ S v → At bill i r → At bill j t →
      ∃ d, UnitCut w d ∧ Priced w p v d ∧ CutSum w r d t := by
    intro i j S v r t ij is' sv ir jt
    have iw := (g.pair is').1
    obtain ⟨A,ia⟩ := Graph.get ga iw
    obtain ⟨B,ib⟩ := Graph.get gb iw
    obtain ⟨x,ax⟩ := law.1.get (Graph.pair ga ia).2
    obtain ⟨y,by'⟩ := coin.1.get (Graph.pair gb ib).2
    obtain ⟨k,hk,sum,price⟩ := step i j A B x y r t ij ia ib ax by' ir jt
    refine ⟨k,hk,?_,sum⟩
    by_cases py : p ∈ₘ y
    · have eq := Z.ext S A fun l => ((e i S is' l).trans (test ia ib by' l)).trans
        (and_iff_right py)
      subst S
      exact law.1.uniq ax sv ▸ price p py
    · have empty : EmptySet S := fun l ls => py ((test ia ib by' l).mp ((e _ _ is' l).mp ls)).1
      exact fun x xv => (law.2.1 S v empty sv x xv).elim
  obtain ⟨_,c⟩ := codeFrac (⟨Z,w,s.1⟩ : Base M) fp
  obtain ⟨D,v,un,dv,bound⟩ := priced_union Z s law g pair c gr le inc
  refine ⟨D,v,dv,bound,?_⟩
  intro t
  rw [un t]
  constructor
  · rintro ⟨i,S,is',ts⟩
    obtain ⟨A,B,y,ia,ib,by',py,ta⟩ := (e _ _ is' t).mp ts
    exact ⟨(Graph.pair ga ia).2.1 t ta,B,y,piece i A B ia ib t ta,by',py⟩
  · rintro ⟨tc,B,y,sec,by',py⟩
    obtain ⟨i,A,ia,ta⟩ := (u t).mp tc
    have iw := (Graph.pair ga ia).1
    obtain ⟨U,iu⟩ := Graph.get gb iw
    obtain ⟨S,is'⟩ := g.get iw
    have eq := Z.ext U B fun r => (piece i A U ia iu t ta r).trans (sec r).symm
    subst U
    exact ⟨i,S,is',(e _ _ is' t).mpr ⟨A,B,y,ia,iu,by',py,ta⟩⟩
end IU845
