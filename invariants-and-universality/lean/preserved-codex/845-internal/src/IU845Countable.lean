import IU845Series
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C coin z o Y q μ f h : M}

/-- Partial sums are actual internal graphs. Their values are the
measures of the initial unions. The last equivalence is equality
of the lower cut of the union measure and the union of the cuts. -/
def CountablyAdditive (w C z μ : M) := ∀ f, BorelSequence w C f → PairwiseDisjoint f →
  ∃ A v h, SeqUnion f A ∧ Borel w C A ∧ At μ A v ∧ UnitCut w v ∧
    PartialGraph w C μ f h ∧ At h z z ∧
    (∀ i j B x y t, Succ i j → At f i B → At μ B y → At h i x → At h j t →
      CutSum w x y t) ∧
    ∀ p, p ∈ₘ v ↔ ∃ i t, At h i t ∧ p ∈ₘ t

theorem FiniteLaw.countable (law : FiniteLaw w μ (Borel w C))
    (Z : ZF M) (s : Scope w C coin z o Y q) : CountablyAdditive w C z μ := by
  intro f g dis
  obtain ⟨A,ab,un⟩ := g.union Z
  obtain ⟨v,av⟩ := law.1.get ab
  obtain ⟨h,ph⟩ := partial_graph Z s law g
  refine ⟨A,v,h,un,ab,av,(law.1.pair av).2,ph,?_,?_,partial_limit Z s law g un av ph⟩
  · have empty := s.2.2.2.1
    obtain ⟨e,he,ew⟩ := s.1.1.1
    have zw : z ∈ₘ w := Z.emptyEq he empty ▸ ew
    have init : Initial f z z := fun t =>
      ⟨fun l => (empty t l).elim,fun ⟨j,_,jz,_⟩ => (empty j jz).elim⟩
    have bz := (scopeEmptyValue Z s).1
    obtain ⟨t,zt⟩ := law.1.get bz
    exact (ph.2 z zw z).mpr ⟨z,init,bz,Z.emptyEq (law.2.1 z t empty zt) empty ▸ zt⟩
  · intro i j B x y t ij ib by' ix jt
    obtain ⟨S,si,_,sx⟩ := (ph.2 i (ph.1.pair ix).1 x).mp ix
    obtain ⟨T,tj,_,tt⟩ := (ph.2 j (ph.1.pair jt).1 t).mp jt
    have ds : Disjoint S B := by
      intro r rs
      obtain ⟨k,D,ki,kd,rd⟩ := (si r).mp rs
      exact dis k i D B (fun e => Z.irrefl i (e ▸ ki)) kd ib r rd
    have u : Union S B T := by
      intro r
      rw [tj r,si r]
      constructor
      · rintro ⟨k,D,kj,kd,rd⟩
        rcases (ij k).mp kj with ki|rfl
        · exact .inl ⟨k,D,ki,kd,rd⟩
        · exact .inr (Graph.uniq g kd ib ▸ rd)
      · rintro (⟨k,D,ki,kd,rd⟩|rb)
        · exact ⟨k,D,(ij k).mpr (.inl ki),kd,rd⟩
        · exact ⟨i,B,(ij i).mpr (.inr rfl),ib,rb⟩
    exact law.2.2.1 S B T x y t ds u sx by' tt

theorem normalized_countable (M : Type u) [L.Structure M] (Z : ZF M)
    (w C coin z o Y q ρ m f : M) (s : Scope w C coin z o Y q)
    (law : FiniteLaw w ρ (Borel w C)) (total : At ρ C m) (ne : m ≠ z)
    (g : Graph f (Borel w C) (fun b => Sub b o))
    (eq : ∀ A v b, At ρ A v → (At f A b ↔ Ratio w o m v b)) :
    Probability w o C f (Borel w C) ∧ CountablyAdditive w C z f := by
  have out := ratio_law M Z w C coin z o Y q ρ m f s law total ne g eq
  have one : Ratio w o m m o := fun _ => ⟨fun h => ⟨h,.inl rfl⟩,And.left⟩
  exact ⟨⟨out,(eq _ _ _ total).mpr one⟩,out.countable Z s⟩
end IU845
