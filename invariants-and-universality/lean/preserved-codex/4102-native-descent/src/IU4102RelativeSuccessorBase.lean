import IU4102ParentMarkerKernels
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem slotMarkerApart {C E j M P R k g h d m x y : V}
    (tag : BinaryRankTags C E j g h) (mark : SlotMarker M P R g h d k j m)
    (xy : val g x y) : ¬ rel E j y m := by
  rcases mark with ⟨_,e⟩|⟨_,_,e⟩ <;> exact markerApart tag xy e

/-- Exact equality at the actual encoded successor slot produced by the
raw evaluator. Unlike existence of compatible witness codes, this binds
the fixed padded graphs already chosen by the native evaluator. -/
theorem actualSuccessorSlotKernel (H : ZF V)
    {w a L A C E Q M P R S i j k l g h d D T U V' prev prev' x y : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (sj : succ j i) (A' : fam A (fun r => le r a))
    (typeA : ∀ r z, val A r z → row C r z)
    (spec : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (pl : ParentPlan w j P) (hR : fam R (el i)) (hS : fam S (el i))
    (rg : ∀ r f, val R r f → RankedRoster w C r f) (sg : ∀ r f, val S r f → RankedRoster w C r f)
    (one : ∀ r s n n', ParentCoord P k r n → ParentCoord P l s n' → r = s)
    (tag : BinaryRankTags C E j g h)
    (gd : graph D (el w) (fun mask => sub mask w))
    (gt : graph T (el w) (fun mask => sub mask w))
    (pr : RankedRoster w C j prev) (ps : RankedRoster w C j prev')
    (ku : val D k U) (lv : val T l V')
    (xx : AddressSlotOutput w C j M P R D prev g h d k x)
    (yy : AddressSlotOutput w C j M P S T prev' g h d l y) :
    rel E i x y ↔
      SelectedMatch E j U V' prev prev' ∧ SelectedMatch E j V' U prev' prev ∧ ParentKernel E P R S k l := by
  obtain ⟨U',m,kU,mk,hx,ex⟩ := xx
  obtain ⟨V'',m',lV,ml,hy,ey⟩ := yy
  have e := unique gd kU ku
  subst U'
  have e := unique gt lV lv
  subst V''
  have ji := (sj j).mpr (.inr rfl)
  have ja : le j a := .inl (subOfLe ha ia j ji)
  have eq := towerEquiv H tw lad ha ja
  have pm := slotMarkerKernel H hw ha lad tw ja A' typeA spec pl hR hS rg sg one tag mk ml
  have fw := paddedMarkerHit hw (typed gd ku).2 (typed gt lv).2 tag.first pr ps eq.2.1 tag.firstEq
    (fun _ _ h => slotMarkerApart tag mk h) (fun _ _ h => slotMarkerApart tag ml h) ex ey
  have rv := paddedMarkerHit hw (typed gt lv).2 (typed gd ku).2 tag.first ps pr eq.2.1 tag.firstEq
    (fun _ _ h => slotMarkerApart tag ml h) (fun _ _ h => slotMarkerApart tag mk h) ey ex
  have cx := (successorDiagramRow H tw ia sj x).mpr hx
  have cy := (successorDiagramRow H tw ia sj y).mpr hy
  constructor
  · intro e
    rcases ((relSame H tw ia).mp e).2.2 with e'|⟨j',sj',p,q⟩|e'
    · exact (e'.1 j ji).elim
    · have e := succUniq H sj' sj
      subst j'
      exact ⟨(fw.mp p).1,(rv.mp q).1,pm.mp (fw.mp p).2⟩
    · exact (e'.1.2 ⟨j,sj⟩).elim
  · rintro ⟨fw',rv',pm'⟩
    have h' := pm.mpr pm'
    exact (relSame H tw ia).mpr ⟨cx,cy,.inr (.inl
      ⟨j,sj,fw.mpr ⟨fw',h'⟩,rv.mpr ⟨rv',eq.2.1 m m' h'⟩⟩)⟩

/-- The selected old values at the first free successor are a real subset
of the fixed dictionary's natural names. Together with the exact
earlier-parent field this classifies the actual generated slot value. -/
theorem successorNamesAndParent (H : ZF V)
    {w a L A C E Q M P R S i j k l g h d D T U V' prev prev' x y Y J₀ : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (sj : succ j i) (A' : fam A (fun r => le r a))
    (typeA : ∀ r z, val A r z → row C r z)
    (spec : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (pl : ParentPlan w j P) (hR : fam R (el i)) (hS : fam S (el i))
    (rg : ∀ r f, val R r f → RankedRoster w C r f) (sg : ∀ r f, val S r f → RankedRoster w C r f)
    (one : ∀ r s n m, ParentCoord P k r n → ParentCoord P l s m → r = s)
    (tag : BinaryRankTags C E j g h)
    (gd : graph D (el w) (fun mask => sub mask w))
    (gt : graph T (el w) (fun mask => sub mask w))
    (pr : RankedRoster w C j prev) (ps : RankedRoster w C j prev')
    (ku : val D k U) (lv : val T l V')
    (xx : AddressSlotOutput w C j M P R D prev g h d k x)
    (yy : AddressSlotOutput w C j M P S T prev' g h d l y)
    (dict : graph Y (OccurrenceDomain C E J₀ i) (el w))
    (coverR : ∀ k x, k ∈ U → val prev k x → ∃ p m, pair p j x ∧ val Y p m)
    (coverS : ∀ k x, k ∈ V' → val prev' k x → ∃ p m, pair p j x ∧ val Y p m)
    (dictKernel : ∀ x y p q n m, pair p j x → pair q j y → val Y p n → val Y q m →
      (n = m ↔ rel E j x y)) :
    ∃ U' V'', SelectedNameSet Y j U prev U' ∧ SelectedNameSet Y j V' prev' V'' ∧
      (rel E i x y ↔ U' = V'' ∧ ParentKernel E P R S k l) := by
  obtain ⟨U',eu⟩ := selectedNameSet H (i := j) (S := U) (f := prev) dict
  obtain ⟨V'',ev⟩ := selectedNameSet H (i := j) (S := V') (f := prev') dict
  have ja : le j a := .inl (subOfLe ha ia j ((sj j).mpr (.inr rfl)))
  have s := selectedNamesEquality H ha lad tw ja ((eu U').mpr rfl) ((ev V'').mpr rfl)
    coverR coverS dictKernel
  have e := actualSuccessorSlotKernel H hw ha lad tw ia sj A' typeA spec pl hR hS rg sg one tag gd gt
    pr ps ku lv xx yy
  exact ⟨U',V'',(eu U').mpr rfl,(ev V'').mpr rfl,e.trans
    ⟨fun ⟨r,t,p⟩ => ⟨s.mpr ⟨r,t⟩,p⟩,fun ⟨e,p⟩ => ⟨(s.mp e).1,(s.mp e).2,p⟩⟩⟩

end IU4102.Native
