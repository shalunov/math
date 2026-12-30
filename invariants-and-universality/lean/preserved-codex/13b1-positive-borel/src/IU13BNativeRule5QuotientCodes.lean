import IU13BNativeRule5QuotientLabels

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Labels
variable {V : ZFCModel.{0}}

/-- At the first level containing a point, membership can be read
directly from the stored hierarchy. -/
theorem first_level {τ W : V.obj} (k : Inaccessible V τ) (w : levels V τ W) :
    ∃ F, V.Map F (V.app W τ) τ ∧
      ∀ x, V.mem x (V.app W τ) → ∀ i, V.mem i τ →
        (V.mem x (V.app W i) ↔ V.app F x = i ∨ V.mem (V.app F x) i) := by
  obtain ⟨_,wm⟩ := w.1
  obtain ⟨r,t⟩ := V.relate (V.app W τ) τ (V.env W)
    (fun q => (∃ X, V.atPair (q 2) (q 1) X ∧ V.mem (q 0) X) ∧
      ∀ j, V.mem j (q 1) → ¬∃ Y, V.atPair (q 2) j Y ∧ V.mem (q 0) Y) (by sets16410)
  change V.Rel (V.app W τ) τ r (fun x i => (∃ X, V.atPair W i X ∧ V.mem x X) ∧
    ∀ j, V.mem j i → ¬∃ Y, V.atPair W j Y ∧ V.mem x Y) at t
  obtain ⟨F,f,least⟩ := select t (by
    intro x hx
    obtain ⟨i,ik,xs⟩ := (w.2 _ (at_top _ _) _).mp hx
    have sk := inaccessible_succ_mem k ik
    have hit := (w.2 _ (below_top sk) x).mpr ⟨_,at_top _ _,xs⟩
    obtain ⟨B,b⟩ := V.cut τ (push W (V.env x))
      (fun q => ∃ X, V.atPair (q 1) (q 0) X ∧ V.mem (q 2) X) (by sets16410)
    change ∀ i, V.mem i B ↔ V.mem i τ ∧ ∃ X, V.atPair W i X ∧ V.mem x X at b
    obtain ⟨a,ab,min⟩ := V.laws.foundation B (nonempty_set
      ((b _).mpr ⟨sk,_,(wm.2 _ (below_top sk)).2,hit⟩))
    obtain ⟨ak,p⟩ := (b _).mp ab
    exact ⟨a,ak,p,fun j ja v => min _ ja ((b _).mpr ⟨k.1.1.1 _ ak _ ja,v⟩)⟩)
  refine ⟨F,f,?_⟩
  intro x hx i ik
  obtain ⟨⟨X,fx,xX⟩,no⟩ := least x hx
  rw [← map_at wm fx] at xX
  constructor
  · intro xi
    rcases k.1.1.2.2 _ _ (f.2 _ hx).1 ik with e|lt|gt
    · exact .inl e
    · exact .inr lt
    · exact (no _ gt ⟨_,(wm.2 _ (below_top ik)).2,xi⟩).elim
  · rintro (e|lt)
    · rwa [← e]
    · exact w.mono k.1.1 (below_top ik) lt _ xX

/-- A single assignment of ordinal labels to Vτ. The labels used
at every earlier level form an initial segment, with no gaps. -/
theorem code_levels {τ W : V.obj} (k : Inaccessible V τ) (w : levels V τ W) :
    ∃ I, V.Map I (V.app W τ) τ ∧ V.InjOn I (V.app W τ) ∧
      ∀ i, V.mem i τ → ∀ x, V.mem x (V.app W i) →
        ∃ a, V.mem a τ ∧ V.atPair I x a ∧
          ∀ b, V.mem b a → ∃ y, V.mem y (V.app W i) ∧ V.atPair I y b := by
  obtain ⟨F,f,first⟩ := first_level k w
  obtain ⟨_,qm,qi,qo⟩ := inaccessible_rank_enumeration k w
  obtain ⟨g,gm,gi,_,_⟩ := inverse qm qi qo
  obtain ⟨r,well,read⟩ := lex_order k.1.1 f gm gm (fun x y hx hy eq _ => gi x y hx hy eq)
  have early {x y i} (hx : V.mem x (V.app W i)) (ik : V.mem i τ)
      (hy : V.mem y (V.app W τ)) (yx : V.atPair r y x) : V.mem y (V.app W i) := by
    have xk := w.mono k.1.1 (at_top _ _) ik _ hx
    rw [first _ hy _ ik]
    rcases read _ _ hy xk yx with e|lt
    · rw [e]
      exact (first _ xk _ ik).mp hx
    · rcases (first _ xk _ ik).mp hx with e|xi
      · exact .inr (e ▸ lt)
      · exact .inr (k.1.1.2.1 _ ik _ xi _ lt)
  obtain ⟨I,label⟩ := initial_labels well k.1.1 (by
    intro x xk B bs low big
    have ik := (f.2 _ xk).1
    have xi := (first _ xk _ ik).mpr (.inl rfl)
    obtain ⟨a,ak,small⟩ := inaccessible_rank_stages_small k w ik
    have sub : V.sub B (V.app W (V.app F x)) := fun y u => early xi ik (bs _ u) (low y u)
    exact smaller k.1 ak (trans big (trans (sub_bound sub) small)))
  refine ⟨I,label.2.1,label.inj well,?_⟩
  intro i ik x xi
  have row := label.2.1.2 _ (w.mono k.1.1 (at_top _ _) ik _ xi)
  refine ⟨_,row.1,row.2,?_⟩
  intro b ba
  obtain ⟨y,yx,yb⟩ := (label.2.2 _ _ row.2).2 _ ba
  exact ⟨y,early xi ik (pair_domain label.2.1 yb).1 yx,yb⟩

/-- The partial inverse is a unary representative on a subset of τ. -/
theorem inverse_codes {τ S I : V.obj} (m : V.Map I S τ) (inj : V.InjOn I S) :
    ∃ D f, V.sub D τ ∧ V.Map f D S ∧ ∀ x a, V.atPair I x a → V.atPair f a x := by
  obtain ⟨D,r⟩ := V.cut τ (V.env I) (fun q => ∃ x, V.atPair (q 1) x (q 0)) (by sets16410)
  change ∀ a, V.mem a D ↔ V.mem a τ ∧ ∃ x, V.atPair I x a at r
  have md : V.Map I S D :=
    ⟨m.1,fun x hx => ⟨(r _).mpr ⟨(m.2 _ hx).1,_,(m.2 _ hx).2⟩,(m.2 _ hx).2⟩⟩
  obtain ⟨f,fm,_,_,left⟩ := inverse md inj (by
    intro a ad
    obtain ⟨x,xa⟩ := ((r _).mp ad).2
    exact ⟨_,(pair_domain m xa).1,map_at m xa⟩)
  refine ⟨D,f,fun _ u => ((r _).mp u).1,fm,?_⟩
  intro x a xa
  have row := md.2 _ (pair_domain m xa).1
  rw [← map_at m xa]
  have ret := (fm.2 _ row.1).2
  rwa [left _ (pair_domain m xa).1] at ret

end IU13B1.RankClock.Rule5.Labels
