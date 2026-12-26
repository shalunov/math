import IU4102RawMaskAgreement
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The exact physical limit code compares precisely every original
rung's two actual raw masks on their own earlier evaluated rosters.
No assumption of parent-independent codes: their original parent
fields are discharged using the preceding physical path prefixes. -/
theorem actualRawPathMaskKernel (H : ZF V)
    {w a L C E Q W A G K M P D D' J J' i R S p q f g : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (layout : RawAddressLayout w a L W P)
    (readParent : ∀ r B k t m, val P r B →
      (ParentCoord B k t m ↔ PhysicalParent w a L W r k t m))
    (ia : i ∈ a) (li : lim i) (rungs : ∀ n r, rel L i n r → ∃ j, succ j r)
    (gA : fam A (fun r => le r a)) (tA : ∀ r x, val A r x → row C r x)
    (tags : ∀ r x y, val G r x → val K r y → BinaryRankTags C E r x y)
    (gG : fam G (fun r => le r a)) (gK : fam K (fun r => le r a))
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (left : RawEvaluation w C a L W A G K M P D J)
    (right : RawEvaluation w C a L W A G K M P D' J')
    (data : RawAddressData w a D) (data' : RawAddressData w a D')
    (pr : past J i R) (ps : past J' i S)
    (out : PathOutput w L W R i p f) (out' : PathOutput w L W S i q g)
    (cf : row C i f) (cg : row C i g) :
    rel E i f g ↔ ∀ n, n ∈ w → RawMaskAgreeAt w L W E D D' J J' i p q n := by
  have dom := layout.omegaSlots i ia li
  have words := layout.words i ia li
  refine limitRungInduction H hw tw (.inl ia) li dom cf cg ?_
  intro n nw
  obtain ⟨x,nx⟩ := total out.1 nw
  obtain ⟨y,ny⟩ := total out'.1 nw
  obtain ⟨r,j,k,V₁,P₁,D₁,prev,g₁,h₁,d₁,sj,pk,o₁⟩ :=
    actualPathSuccessorRungRead H ha ia lad (rungs n) pr out left nx
  obtain ⟨r',j',l,V₂,P₂,D₂,prev',g₂,h₂,d₂,sj',ql,o₂⟩ :=
    actualPathSuccessorRungRead H ha ia lad (rungs n) ps out' right ny
  have nr : rel L i n r := by obtain ⟨_,_,e,_⟩ := pk; exact e
  have nr' : rel L i n r' := by obtain ⟨_,_,e,_⟩ := ql; exact e
  have e := ladderRankUnique lad nr' nr
  subst r'
  have e := succUniq H sj' sj
  subst j'
  have e := unique layout.parents o₂.plan o₁.plan
  have e₁ := unique gG o₂.edgeTag o₁.edgeTag
  have e₂ := unique gK o₂.parentTag o₁.parentTag
  have e₃ := unique gA o₂.defaultCode o₁.defaultCode
  subst P₂; subst g₂; subst h₂; subst d₂
  have ra := ha.1 i ia r (ladderRankBelow lad nr)
  have histD : (fun t : V => t ∈ r ∧ el a t) = el r :=
    funext fun t => propext (and_iff_left_of_imp fun tr => ha.1 r ra t tr)
  have v₁ : fam V₁ (el r) := histD ▸ familyPast left.1 o₁.history
  have v₂ : fam V₂ (el r) := histD ▸ familyPast right.1 o₂.history
  have ck₁ (t v : V) (tv : val V₁ t v) : RankedRoster w C t v :=
    (left.2 t v (ha.1 r ra t (typed v₁ tv).1) ((valPast o₁.history).mp tv).2).choose_spec.2.1
  have ck₂ (t v : V) (tv : val V₂ t v) : RankedRoster w C t v :=
    (right.2 t v (ha.1 r ra t (typed v₂ tv).1) ((valPast o₂.history).mp tv).2).choose_spec.2.1
  have pl := layout.plan r j P₁ o₁.plan sj
  have phys := readParent r P₁
  have phr (k t m : V) := phys k t m o₁.plan
  have bg := tags j g₁ h₁ o₁.edgeTag o₁.parentTag
  have gd := data.successor r j D₁ o₁.payload sj
  have gt := data'.successor r j D₂ o₂.payload sj
  have ep := ck₁ j prev o₁.previous
  have ep' := ck₂ j prev' o₂.previous
  obtain ⟨U,_,ku,_,_⟩ := o₁.output
  obtain ⟨V',_,lv,_,_⟩ := o₂.output
  have selected := rawMaskAgreeAtExact (E := E) H hw lad words data data' left.1 right.1
    sj pk ql o₁.payload o₂.payload ((valPast o₁.history).mp o₁.previous).2
    ((valPast o₂.history).mp o₂.previous).2 ku lv
  refine (rungAgreementAt lad out.1 out'.1 nr nx ny).trans ?_
  rcases natCases H hw n nw with nz|⟨m,mw,mn⟩
  · have root := rootRungMaskKernel H hw ha lad tw space ia (.inl ra) nz sj pk ql phr gA tA eM
      pl v₁ v₂ ck₁ ck₂ bg gd gt ep ep' ku lv o₁.output o₂.output
    exact root.trans ⟨fun h => ⟨selected.mpr h,fun m s => (nz m (succMem s)).elim⟩,
      fun ⟨m,_⟩ => selected.mp m⟩
  · obtain ⟨b,mb⟩ := total out.1 mw
    obtain ⟨c,mc⟩ := total out'.1 mw
    obtain ⟨s,k₀,t,pk₀,st,kb⟩ := physicalLocationOfPick ((out.2 m b).mp mb).2
    obtain ⟨s',l₀,u,ql₀,s'u,lc⟩ := physicalLocationOfPick ((out'.2 m c).mp mc).2
    have ms : rel L i m s := by obtain ⟨_,_,e,_⟩ := pk₀; exact e
    have ms' : rel L i m s' := by obtain ⟨_,_,e,_⟩ := ql₀; exact e
    have e := ladderRankUnique lad ms' ms
    subst s'
    have sr := ladderStrict lad nr ms (succMem mn)
    have jst := (valPast pr).mp st
    have jsu := (valPast ps).mp s'u
    have st' := (valPast o₁.history).mpr ⟨sr,jst.2⟩
    have su' := (valPast o₂.history).mpr ⟨sr,jsu.2⟩
    have kernel := successorRungMaskKernel H hw ha lad tw space ia (.inl ra) sj nw mw mn
      pk ql pk₀ ql₀ phr gA tA eM pl v₁ v₂ ck₁ ck₂ bg gd gt ep ep' ku lv o₁.output o₂.output st' su' kb lc
    have prevEq := rungAgreementAt (E := E) lad out.1 out'.1 ms mb mc
    exact kernel.trans ⟨fun ⟨fwd,rev,bc⟩ => ⟨selected.mpr ⟨fwd,rev⟩,fun l ls =>
      (succUniq H ls mn).symm ▸ prevEq.mpr bc⟩,
      fun ⟨ml,h⟩ => ⟨(selected.mp ml).1,(selected.mp ml).2,prevEq.mp (h m mn)⟩⟩

end IU4102.Native
