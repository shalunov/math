import IU885Dichotomy
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {c f μ Q p q x : M}

theorem point_borel (t : x ∈ₘ power ωₘ) : Bor (pair x x) := by
  let P (i y : M) := IU845.E y (power ωₘ) ∧ IU845.MatchBits i x y
  have d : IU845.D (fun a : Fin 2 → M => P (a 0) (a 1)) := by
    unfold P IU845.MatchBits
    by_formula
  obtain ⟨A,b,e⟩ := (IU851.Join.host (model M)).borelAll (IU851.Join.sameOmega (model M))
    (power ωₘ) P d (fun i k => by
      obtain ⟨B,w⟩ := (IU851.Join.host (model M)).cylinder (power ωₘ) i x
      exact ⟨B,w.borel k t,w⟩)
  suffices r : A = pair x x from r ▸ b
  apply ZF.ext
  intro y
  rw [pair_spec,or_self_iff]
  constructor
  · intro h
    obtain ⟨v,u⟩ := (e y).mp h
    apply ZF.ext
    intro i
    have l (k : i ∈ₘ ωₘ) : i ∈ₘ y ↔ i ∈ₘ x :=
      ((u _ (next_nat k)).2 _ ((mem_succ _ _).mpr (.inr rfl))).symm
    exact ⟨fun j => (l (power_spec.mp v _ j)).mp j,fun j => (l (power_spec.mp t _ j)).mpr j⟩
  rintro rfl
  exact (e _).mpr ⟨t,fun _ _ => ⟨t,fun _ _ => Iff.rfl⟩⟩

theorem point_null (g : Law c f μ) (ad : AD M) (s : Scope μ Q p) (t : x ∈ₘ power ωₘ) :
    edge μ (pair x x) ∅ₘ := by
  have z := IU851.Join.host (model M)
  obtain ⟨u,e⟩ := g.graph.get (point_borel t)
  suffices v : IU845.EmptySet u from z.emptyEq v s.2.2.2.1 ▸ e
  by_contra ne
  obtain ⟨a,k,r⟩ := small_recip (g.graph.pair e).2 ne
  have ha := nat822.mp a.ok
  obtain ⟨B,b⟩ := z.cylinder (power ωₘ) a.val x
  obtain ⟨y,f'⟩ := g.graph.get (b.borel ha t)
  have l : Sub (pair x x) B := by
    intro v j
    obtain rfl : v = x := or_self_iff.mp (pair_spec.mp j)
    exact (b _).mpr ⟨t,fun _ _ => Iff.rfl⟩
  have m : code (⟨1,a,k⟩ : Price M) ∈ₘ y :=
    (g.fair ad).1.1.mono z s.1 e f' l _ (edge_iff.mp r)
  obtain ⟨d,h⟩ := IU822Internal.Fair.twoPower_exists (zf822 M) a.ok
  have j := (k_nat _ ha).power
  obtain rfl : d = (card (power a.val)).val := (sizeAt j).mp ⟨nat822.mp h.2.1,power_count h⟩
  have v := (below_price (⟨1,a,k⟩ : Price M) ⟨1,card (power a.val),count_power_pos ha⟩).mp
    (((g.cylinder ha h t b f') _).mp m).2
  change 1 * card (power a.val) < 1 * a at v
  rw [one_mul,one_mul] at v
  have b' : Sub a.val (power a.val) := fun _ u => power_spec.mpr (nat_trans _ ha _ u)
  exact (not_lt_of_ge (card_le j b')) (by rwa [card_nat])

theorem fibre_null (g : Law c f μ) (ad : AD M) (s : Scope μ Q p) (v : q ∈ₘ Q) :
    ∃ A, edge μ A ∅ₘ ∧ ∀ x, x ∈ₘ A ↔ edge p x q := by
  obtain ⟨F,m,j⟩ := s.2.2.2.2.2.2.2.2 q v
  let P (i x : M) := IU845.At F x i
  have d : IU845.D (fun a : Fin 2 → M => P (a 0) (a 1)) := by unfold P; by_formula
  have z := IU851.Join.host (model M)
  obtain ⟨A,e,k⟩ := IU845.null_union z s P d (by
    intro i _
    by_cases h : ∃ x, edge F x i
    · obtain ⟨x,h⟩ := h
      refine ⟨_,point_null g ad s (m.pair h).1.1,fun y => ?_⟩
      change y ∈ₘ pair x x ↔ edge F y i
      rw [pair_spec,or_self_iff]
      exact ⟨fun e => e.symm ▸ h,fun l => j _ _ _ l h⟩
    exact ⟨_,(IU845.scopeEmptyValue z s).2,fun x => iff_of_false (s.2.2.2.1 x) (fun l => h ⟨x,l⟩)⟩)
  refine ⟨A,e,fun x => (k x).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,_,w⟩
    exact (m.pair w).1.2
  intro h
  obtain ⟨i,w⟩ := m.get ⟨(IU845.Graph.pair s.2.2.2.2.2.2.1 h).1,h⟩
  exact ⟨i,(m.pair w).2,w⟩
