import WClasses1796

/-! The regular-open calculation with actual W-name graphs. The smaller-list
obstruction allows arbitrary WTests hosts. Exact upper bounds here apply to
the externally indexed classes of small presentations. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal EastonBV EastonBV.Name IU1631 IU1632 ZeroQuot
open InvariantsUniversality.ModelHistory
universe u

def Misses (G : WTests.{u}) {I : Type u} (H : I → WTests.{u}) : Prop :=
  ∀ i (b : C.{u}) F, Morph b G (H i) F → b = ⊥

theorem separated_misses (h : GCH.{u}) {J : Type u} (hj : #J < 2 ^ K)
    (H : J → WTests.{u}) :
    (∀ q : ℕ, q.Prime → ∃ V : Field.{u}, Listed V ∧ Primes q V ∧
      CountableBased (tests V) ∧ Commuting (tests V) ∧
      (∀ x : (tests V).Section, x ^ q = 1) ∧ Misses (tests V) H) ∧
    (∀ p : ℝ, 2 < p → ∃ V : Field.{u}, BanachField p V ∧
      CountableBased (tests V) ∧ Commuting (tests V) ∧ Misses (tests V) H ∧
      ∀ (M : WTests.{u}) D, Chart M V D → Misses M H) := by
  obtain ⟨pr,re⟩ := omitted_names h hj H
  have lose (V : Field.{u}) (e : (⨆ j, (H j).admits V) = ⊥) (M : WTests.{u})
      (D : W.{u}) (c : Chart M V D) : Misses M H :=
    fun i _ _ m => bot_unique ((m.traces c).trans_eq (iSup_eq_bot.mp e i))
  constructor
  · intro q hq
    obtain ⟨V,d,p,e⟩ := pr q hq
    exact ⟨V,d,p,base V,swap V,exponent V p,lose V e _ _ (chart V)⟩
  · intro p hp
    obtain ⟨V,d,hv,e⟩ := re p hp
    exact ⟨V,⟨d,hv⟩,base V,swap V,lose V e _ _ (chart V),lose V e⟩

def Calculated (P : WTests.{u} → Prop) : Prop :=
  Exact P Embeds (2 ^ K) ∧ (¬ ∃ H, P H ∧ ∀ G, P G → Embeds H G) ∧
    ∀ (J : Type u), #J < 2 ^ K → ∀ H : J → WTests.{u}, ∃ G, P G ∧ Misses G H

theorem calculate (h : GCH.{u}) (P : WTests.{u} → Prop) (hs : ∀ M, P M → Based M)
    (low : ∀ (J : Type u), #J < 2 ^ K → ∀ H : J → WTests.{u}, ∃ G, P G ∧ Misses G H) :
    Calculated P := by
  have ex : Exact P Embeds (2 ^ K) := by
    refine exact_of_upper_lower (table_upper h P fun M hm => (hs M hm).1) ?_
    intro J H cov
    by_contra! hj
    obtain ⟨G,hg,miss⟩ := low J hj H
    obtain ⟨j,F,m,_⟩ := cov.2 G hg
    exact top_ne_bot (miss j _ F m)
  exact ⟨ex,no_single ex (one_lt_aleph0.trans (fixedK_uncountable.trans (cantor _))),low⟩

theorem group_numbers (h : GCH.{u}) :
    Calculated CountableBased.{u} ∧
    Calculated (fun M : WTests.{u} => CountableBased M ∧ Commuting M) ∧
    Calculated (fun M : WTests.{u} => Based M ∧ Commuting M) ∧
    ∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
      Calculated (fun M : WTests.{u} => CountableBased M ∧ Laws T M) := by
  refine ⟨calculate h _ (fun _ e => e.1) ?_,calculate h _ (fun _ e => e.1.1) ?_,
    calculate h _ (fun _ e => e.1) ?_,?_⟩
  · intro J hj H
    obtain ⟨V,_,_,c,_,_,m⟩ := (separated_misses h hj H).1 2 Nat.prime_two
    exact ⟨tests V,c,m⟩
  · intro J hj H
    obtain ⟨V,_,_,c,a,_,m⟩ := (separated_misses h hj H).1 2 Nat.prime_two
    exact ⟨tests V,⟨c,a⟩,m⟩
  · intro J hj H
    obtain ⟨V,_,_,c,a,_,m⟩ := (separated_misses h hj H).1 2 Nat.prime_two
    exact ⟨tests V,⟨c.1,a⟩,m⟩
  · intro T ht
    obtain ⟨q,hq,g⟩ := variety T ht
    refine calculate h _ (fun _ e => e.1.1) ?_
    intro J hj H
    obtain ⟨V,_,p,c,_,_,m⟩ := (separated_misses h hj H).1 q hq
    exact ⟨tests V,⟨c,g V p⟩,m⟩

def Presents (p : ℝ) (M : WTests.{u}) : Prop :=
  ∃ V : Field.{u}, BanachField p V ∧ tests V = M

theorem additive_numbers (h : GCH.{u}) (p : ℝ) (hp : 2 < p) :
    Calculated (Presents.{u} p) := by
  refine calculate h _ ?_ ?_
  · rintro _ ⟨V,_,rfl⟩
    exact (base V).1
  · intro J hj H
    obtain ⟨V,hv,_,_,m,_⟩ := (separated_misses h hj H).2 p hp
    exact ⟨tests V,⟨V,hv,rfl⟩,m⟩

/-- Simultaneous ground and named conclusions. These concern different
categories. This is not a claim that ZFC has a model. -/
theorem ground_and_named (h : GCH.{u}) :
    Positive fixedK.{u} ∧ IU1794.AllFaces C.{u} K fixedTheta ∧
    Calculated CountableBased.{u} ∧
    Calculated (fun M : WTests.{u} => CountableBased M ∧ Commuting M) ∧
    Calculated (fun M : WTests.{u} => Based M ∧ Commuting M) ∧
    (∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
      Calculated (fun M : WTests.{u} => CountableBased M ∧ Laws T M)) ∧
    ∀ p : ℝ, 2 < p → Calculated (Presents.{u} p) := by
  obtain ⟨a,b,c,d⟩ := group_numbers h
  exact ⟨ground h,(cube_faces h).2.2,a,b,c,d,additive_numbers h⟩

end FixedCardinal.SectionHost
