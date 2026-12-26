import IU845Free
import IU845Score

namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C z o Y q U τ coin H ρ N : M}

theorem ZF.hasUnion (Z : ZF M) (a b : M) : ∃ t, Union a b t := by
  obtain ⟨p,hp⟩ := Z.pair a b
  obtain ⟨t,ht⟩ := Z.union p
  refine ⟨t,?_⟩
  intro x
  rw [ht x]
  constructor
  · rintro ⟨c,hc,hx⟩
    rcases (hp c).mp hc with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · exact fun h => h.elim (fun ha => ⟨a,(hp a).mpr (.inl rfl),ha⟩)
      (fun hb => ⟨b,(hp b).mpr (.inr rfl),hb⟩)

theorem ZF.relation (Z : ZF M) (C Y : M) (R : M → M → Prop)
    (dr : D (fun v : Fin 2 → M => R (v 0) (v 1))) :
    ∃ H, Relation C Y H ∧ ∀ r y, r ∈ₘ C → y ∈ₘ Y → (At H r y ↔ R r y) := by
  obtain ⟨A,ha⟩ := Z.hasUnion C Y
  obtain ⟨P,hp⟩ := Z.power A
  obtain ⟨B,hb⟩ := Z.power P
  let E' (p : M) := ∃ r y, r ∈ₘ C ∧ y ∈ₘ Y ∧ OP r y p ∧ R r y
  have d : D (fun v : Fin 1 → M => E' (v 0)) := by
    unfold E'
    apply dEx
    apply dEx
    apply dAnd
    · by_formula
    apply dAnd
    · by_formula
    apply dAnd
    · by_formula
    exact Set.Definable.preimage_comp
      (![Sum.inl (Sum.inr 0), Sum.inr 0] : Fin 2 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1) dr
  obtain ⟨H,hH⟩ := Z.sep B E' d
  refine ⟨H,?_,?_⟩
  · intro p h
    obtain ⟨_,r,y,hr,hy,t,_⟩ := (hH p).mp h
    exact ⟨r,y,hr,hy,t⟩
  intro r y hr hy
  constructor
  · rintro ⟨p,h,t⟩
    obtain ⟨_,a,b,_,_,s,e⟩ := (hH p).mp h
    obtain ⟨rfl,rfl⟩ := opInj t s
    exact e
  · intro h
    obtain ⟨p,t⟩ := Z.hasOP r y
    refine ⟨p,(hH p).mpr ⟨(hb p).mpr ?_,r,y,hr,hy,t,h⟩,t⟩
    obtain ⟨a,b,s,u,k⟩ := t
    intro i hi
    apply (hp i).mpr
    intro x hx
    have ra := (ha r).mpr (.inl hr)
    have ya := (ha y).mpr (.inr hy)
    rcases (k i).mp hi with rfl|rfl
    · exact (((s x).mp hx).elim id id).symm ▸ ra
    · exact ((u x).mp hx).elim (fun e => e.symm ▸ ra) (fun e => e.symm ▸ ya)

theorem ZF.row (Z : ZF M) (Y H r : M) : ∃ A, Row Y H r A :=
  Z.sep Y (fun y => At H r y) (dAt (atomParam H) (atomParam r) (atomVar 0))

def Err (Y U H r y : M) := ¬ (At H r y ↔ InRows Y U H r)

theorem UF.errorRow (hu : UF Y U) (Z : ZF M) (H r : M) :
    ∃ D, Sub D Y ∧ ¬ D ∈ₘ U ∧ ∀ y, y ∈ₘ Y → (y ∈ₘ D ↔ Err Y U H r y) := by
  obtain ⟨A,ha⟩ := Z.row Y H r
  have ay : Sub A Y := fun y hy => ((ha y).mp hy).1
  have eu : InRows Y U H r ↔ A ∈ₘ U := by
    refine ⟨?_,fun h => ⟨A,ha,h⟩⟩
    rintro ⟨B,hb,bu⟩
    exact Z.ext B A (fun y => (hb y).trans (ha y).symm) ▸ bu
  by_cases h : A ∈ₘ U
  · obtain ⟨B,hb⟩ := Z.hasDiff Y A
    refine ⟨B,fun y hy => ((hb y).mp hy).1,fun e => (hu.diff ay hb).mp e h,?_⟩
    intro y hy
    simp only [Err,eu,h,hb y,ha y,hy,true_and,iff_true]
  · refine ⟨A,ay,h,?_⟩
    intro y hy
    simp only [Err,eu,h,ha y,hy,true_and,iff_false,not_not]

/-- Construct the disagreement set on *representative* tapes, with
completed-null horizontal measure for each individual first tape. -/
theorem representative_error_rows (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ) (rep : Represents w C Y q ρ τ)
    (H : M) :
    ∃ K, Relation C C K ∧
      (∀ r t y, r ∈ₘ C → At q t y → (At K r t ↔ Err Y U H r y)) ∧
      ∀ r, r ∈ₘ C → Null w C ρ z (fun t => At K r t) := by
  have hq := s.2.2.2.2.2.2.1
  let R (r t : M) := ∃ y, At q t y ∧ Err Y U H r y
  have d : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by
    unfold R Err InRows Row
    by_formula
  obtain ⟨K,hK,he⟩ := Z.relation C C R d
  refine ⟨K,hK,?_,?_⟩
  · intro r t y hr h
    rw [he r t hr (Graph.pair hq h).1]
    refine ⟨?_,fun e => ⟨y,h,e⟩⟩
    rintro ⟨v,hv,bad⟩
    exact Graph.uniq hq hv h ▸ bad
  · intro r hr
    obtain ⟨A,ay,na,err⟩ := hu.errorRow Z H r
    obtain ⟨S,v,pre,⟨_,_,B,_,b,_,sb,_,bv⟩,a⟩ := rep.2.2 A ay
    have e := ind.1.uniq a ((ind.atZero (s.distinct Z) ay).mpr na)
    refine ⟨B,b,e ▸ bv,?_⟩
    intro t ht kt
    obtain ⟨y,ty,ey⟩ := (he r t hr ht).mp kt
    exact sb t ((pre t).mpr ⟨ht,y,ty,(err y (Graph.pair hq ty).2).mpr ey⟩)

/-- The pointwise consequence of commutation is independent of any
interchange of integrals. A single counted fibre and one exceptional
Borel null set cover all tapes with nonzero score. -/
theorem commutation_cover (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ)
    (comm : Commutes w C coin z Y U) (N : M) :
    ∃ y f B, y ∈ₘ Y ∧
      Graph f (fun t => t ∈ₘ C ∧ At q t y) (fun i => i ∈ₘ w) ∧
      InjectiveGraph f ∧ Borel w C B ∧ At coin B z ∧
      ∀ r, r ∈ₘ C → ¬ Score C Y q τ N r z → r ∈ₘ B ∨ Hits C q N r y := by
  have d : D (fun v : Fin 2 → M => Hits C q N (v 0) (v 1)) := by
    unfold Hits
    by_formula
  obtain ⟨H,hH,h⟩ := Z.relation C Y (Hits C q N) d
  obtain ⟨G,gu,hg⟩ := comm H hH
  obtain ⟨y,gy⟩ := Classical.not_forall.mp (hu.notEmpty gu)
  have hy := Classical.byContradiction gy
  have yy := hu.1 G gu y hy
  obtain ⟨f,hf,inj⟩ := s.2.2.2.2.2.2.2.2 y yy
  obtain ⟨B,b,hb,bad⟩ := hg y hy
  refine ⟨y,f,B,yy,hf,inj,b,hb,?_⟩
  intro r hr nz
  apply or_iff_not_imp_left.mpr
  intro rb
  have eq : At H r y ↔ InRows Y U H r := Classical.byContradiction fun e => rb (bad r hr e)
  obtain ⟨A,ha⟩ := Z.hitImage C Y q N r
  apply (h r y hr yy).mp
  apply eq.mpr
  refine ⟨A,?_,?_⟩
  · exact fun v => (ha v).trans (and_congr_right fun vy => (h r v hr vy).symm)
  · exact Classical.byContradiction fun no =>
      nz ⟨A,ha,(ind.atZero (s.distinct Z) (fun x hx => ((ha x).mp hx).1)).mpr no⟩

end IU845
