import FragGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

theorem add_edge (V : ZFCModel.{0}) (f x y i j : V.obj) :
    V.atPair (V.adjoin f (V.ordered x y)) i j ↔ V.atPair f i j ∨ i = x ∧ j = y := by
  unfold Sets.atPair
  rw [V.adjoin_iff]
  exact or_congr Iff.rfl ⟨ordered_inj (M := V),fun ⟨a,b⟩ => by rw [a,b]⟩

theorem Graph.extend (g : Graph V A B T f) (n : ¬V.mem x B)
    (c : ∀ i, V.mem i A → V.mem i x → V.mem i B) : ∃ y, Value V A x y := by
  obtain ⟨y,t⟩ := V.cut T (push A (push x (V.env f)))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.mem i (s 2) ∧ V.atPair (s 3) i (s 0)) (by int16410)
  change ∀ j, V.mem j y ↔ V.mem j T ∧ ∃ i, V.mem i A ∧ V.mem i x ∧ V.atPair f i j at t
  let p := V.adjoin f (V.ordered x y)
  have old (u v) (m : V.mem u B) : V.atPair p u v ↔ V.atPair f u v :=
    (add_edge _ _ _ _ _ _).trans ⟨fun h => h.elim id (fun e => (n (e.1 ▸ m)).elim),Or.inl⟩
  refine ⟨y,p,?_,(add_edge _ _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i j m a
  have lift (d : ∀ u, V.mem u A → V.mem u i → V.mem u B) :
      (∀ u, V.mem u A → V.mem u i → ∃ v, V.atPair p u v) ∧
      (∀ v, (∃ u, V.mem u A ∧ V.mem u i ∧ V.atPair p u v) ↔
        ∃ u, V.mem u A ∧ V.mem u i ∧ V.atPair f u v) := by
    constructor
    · intro u r s
      obtain ⟨_,v,h⟩ := (g.good _).mp (d _ r s)
      exact ⟨_,(old _ v (d _ r s)).mpr (g.edge.mpr ⟨r,h⟩)⟩
    exact fun _ => exists_congr fun _ => and_congr_right fun r => and_congr_right fun s =>
      old _ _ (d _ r s)
  rcases (add_edge _ _ _ _ _ _).mp a with b|⟨rfl,rfl⟩
  · obtain ⟨l,w⟩ := g.piece _ _ m b
    obtain ⟨d,e⟩ := lift (by
      intro u r s
      obtain ⟨v,h⟩ := l _ r s
      exact (g.good _).mpr ⟨r,v,(g.edge.mp h).2⟩)
    exact ⟨d,fun v => (w v).trans (e v).symm⟩
  obtain ⟨d,e⟩ := lift c
  refine ⟨d,fun v => (t v).trans (Iff.trans ?_ (e v).symm)⟩
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨u,r,s,l⟩ := h
  exact (g.range _).mpr ⟨u,c _ r s,(g.edge.mp l).2⟩

theorem Graph.total (g : Graph V A B T f) : A = B := by
  apply V.laws.ext
  intro x
  refine ⟨?_,fun m => ((g.good _).mp m).1⟩
  intro m
  by_contra n
  obtain ⟨S,s⟩ := V.cut A (V.env B) (fun e => ¬ V.mem (e 0) (e 1)) (by int16410)
  obtain ⟨i,h,l⟩ := V.laws.foundation _ (nonempty_set ((s x).mpr ⟨m,n⟩))
  obtain ⟨u,v⟩ := (s _).mp h
  apply v
  apply (g.good _).mpr
  exact ⟨u,g.extend v fun j a b => Classical.byContradiction fun z => l _ b ((s j).mpr ⟨a,z⟩)⟩

end IU13B2.Dyadic.Fragment
