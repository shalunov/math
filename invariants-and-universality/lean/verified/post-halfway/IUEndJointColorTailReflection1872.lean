import IUPrintedTheorem454Stock

universe u v
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function
open Chapter4 Chapter4.Interval Chapter4.FiberTests
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1800000

def jointTailRank {a u₀ : Ordinal.{u}} (hu : u₀≤a) (r : Rank (a-u₀)) : Rank a :=
  ⟨u₀+r.1,by
    have h : u₀+r.1 < u₀+(a-u₀) := add_lt_add_right r.2 u₀
    rwa [Ordinal.add_sub_cancel_of_le hu] at h⟩

theorem jointTailRank_lower {a u₀ : Ordinal.{u}} (hu : u₀≤a) (r : Rank (a-u₀)) :
    u₀≤(jointTailRank hu r).1 := le_self_add

theorem jointTailRank_strictMono {a u₀ : Ordinal.{u}} (hu : u₀≤a) : StrictMono (jointTailRank hu) :=
  fun r s h=>by
    change u₀+r.1 < u₀+s.1
    exact add_lt_add_right (show r.1<s.1 from h) _

def jointTailRankRead {a u₀ : Ordinal.{u}} (r : Rank a) (hr : u₀≤r.1) : Rank (a-u₀) :=
  ⟨r.1-u₀,by
    change r.1-u₀<a-u₀
    rw [←add_lt_add_iff_left (a:=u₀),Ordinal.add_sub_cancel_of_le hr,
      Ordinal.add_sub_cancel_of_le (hr.trans r.2.le)]
    exact r.2⟩

theorem jointTailRank_read_back {a u₀ : Ordinal.{u}} (hu : u₀≤a) (r : Rank a) (hr : u₀≤r.1) :
    jointTailRank hu (jointTailRankRead r hr)=r :=
  Subtype.ext (Ordinal.add_sub_cancel_of_le hr)

theorem jointTailRank_read_inverse {a u₀ : Ordinal.{u}} (hu : u₀≤a) (r : Rank (a-u₀)) :
    jointTailRankRead (jointTailRank hu r) (jointTailRank_lower hu r)=r :=
  (jointTailRank_strictMono hu).injective (jointTailRank_read_back hu _ _)

theorem jointTailRank_adjacent {a u₀ : Ordinal.{u}} (hu : u₀≤a) (r s : Rank (a-u₀)) :
    (jointTailRank hu s).1=(jointTailRank hu r).1+1 ↔ s.1=r.1+1 := by
  change u₀+s.1=(u₀+r.1)+1 ↔ _
  rw [add_assoc,add_right_inj]

theorem jointTailRank_bad_valid {a u₀ : Ordinal.{u}} (hu : u₀≤a) (r : Rank (a-u₀)) :
    (jointTailRank hu r).1+1<a ↔ r.1+1<a-u₀ := by
  change (u₀+r.1)+1<a ↔ _
  rw [add_assoc]
  simpa only [Ordinal.add_sub_cancel_of_le hu] using
    (add_lt_add_iff_left (a:=u₀) (b:=r.1+1) (c:=a-u₀))

def jointTailSymbol {a u₀ : Ordinal.{u}} (hu : u₀≤a) (s : PrintedPairSymbols (a-u₀)) :
    PrintedPairSymbols a :=
  ⟨(jointTailRank hu s.1.1,s.1.2),s.2.imp id ((jointTailRank_bad_valid hu _).mpr)⟩

theorem jointTailSymbol_injective {a u₀ : Ordinal.{u}} (hu : u₀≤a) :
    Injective (jointTailSymbol hu) := by
  intro s t eq
  have h₁ := congrArg (fun p : PrintedPairSymbols a=>p.1.1) eq
  have h₂ := congrArg (fun p : PrintedPairSymbols a=>p.1.2) eq
  exact Subtype.ext (Prod.ext ((jointTailRank_strictMono hu).injective h₁) h₂)

def jointTailSymbolRead {a u₀ : Ordinal.{u}} (hu : u₀≤a)
    (p : PrintedPairSymbols a) (hp : u₀≤p.1.1.1) : PrintedPairSymbols (a-u₀) :=
  let r := jointTailRankRead p.1.1 hp
  ⟨(r,p.1.2),p.2.imp id (fun h=>by
    have hh := jointTailRank_bad_valid hu r
    rw [show jointTailRank hu r=p.1.1 from jointTailRank_read_back hu _ _] at hh
    exact hh.mp h)⟩

theorem jointTailSymbol_read_back {a u₀ : Ordinal.{u}} (hu : u₀≤a)
    (p : PrintedPairSymbols a) (hp : u₀≤p.1.1.1) :
    jointTailSymbol hu (jointTailSymbolRead hu p hp)=p :=
  Subtype.ext (Prod.ext (jointTailRank_read_back hu p.1.1 hp) rfl)

theorem jointTailSymbol_read_inverse {a u₀ : Ordinal.{u}} (hu : u₀≤a)
    (p : PrintedPairSymbols (a-u₀)) :
    jointTailSymbolRead hu (jointTailSymbol hu p) (jointTailRank_lower hu p.1.1)=p :=
  jointTailSymbol_injective hu (jointTailSymbol_read_back hu _ _)

theorem jointTailForced_up {a u₀ : Ordinal.{u}} (hu : u₀≤a) {T : Set (Rank a)}
    {p : PrintedPairSymbols (a-u₀)}
    (hp : p∈PrintedForcedAlphabet (jointTailRank hu ⁻¹' T)) :
    jointTailSymbol hu p∈PrintedForcedAlphabet T := by
  refine ⟨hp.1,?_⟩
  intro bad
  obtain ⟨r,hr,adj⟩ := hp.2 bad
  exact ⟨jointTailRank hu r,hr,(jointTailRank_adjacent hu p.1.1 r).mpr adj⟩

def jointTailForced_level_iso {a u₀ : Ordinal.{u}} (hu : u₀≤a)
    (T : Set (Rank a)) (above : ∀ r∈T,u₀≤r.1) :
    (jointTailRank hu ⁻¹' T : Set (Rank (a-u₀))) ≃o T := by
  let f : (jointTailRank hu ⁻¹' T : Set (Rank (a-u₀)))→T := fun r=>⟨jointTailRank hu r.1,r.2⟩
  have m : StrictMono f := fun _ _ h=>jointTailRank_strictMono hu h
  have sur : Surjective f := by
    intro r
    let x := jointTailRankRead r.1 (above r.1 r.2)
    have eq : jointTailRank hu x=r.1 := jointTailRank_read_back hu _ _
    have hx : x∈jointTailRank hu ⁻¹' T := by
      change jointTailRank hu x∈T
      rw [eq]
      exact r.2
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  exact StrictMono.orderIsoOfSurjective f m sur

def shiftedJointSymbolColor {a u₀ : Ordinal.{u}} (hu : u₀≤a)
    {C : Type v} (default : C) (q : PrintedPairSymbols (a-u₀)→C) (p : PrintedPairSymbols a) : C :=
  if h : u₀≤p.1.1.1 then q (jointTailSymbolRead hu p h) else default

theorem shiftedJointSymbolColor_read {a u₀ : Ordinal.{u}} (hu : u₀≤a)
    {C : Type v} (default : C) (q : PrintedPairSymbols (a-u₀)→C)
    (p : PrintedPairSymbols (a-u₀)) :
    shiftedJointSymbolColor hu default q (jointTailSymbol hu p)=q p := by
  have h : u₀≤(jointTailSymbol hu p).1.1.1 := jointTailRank_lower hu p.1.1
  unfold shiftedJointSymbolColor
  rw [dite_eq_left h]
  exact congrArg q (jointTailSymbol_read_inverse hu p)

/-- A copy in a fixed original prefix fibre forces a whole typed
alphabet in the shifted height. We do not recode its rosters or make
any measurability assumption on the original fibre itself. -/
theorem shifted_joint_copy_forced_alphabet {a b u₀ : Ordinal.{u}} (hu : u₀≤a)
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : 0<b)
    (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
    (red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y))
    (common : ∀ x y,ActualPrefix N u₀ (f x) (f y)) :
    ∃ U : Set (Rank (a-u₀)), Nonempty (U ≃o Rank b) ∧
      jointTailSymbol hu '' PrintedForcedAlphabet U ⊆
        range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red) := by
  obtain ⟨T,⟨e⟩,all⟩ := printed_forced_types_4_5_3_lower M N cb ca hb f mf red
  have above (r : Rank a) (hr : r∈T) : u₀≤r.1 := by
    let s : PrintedPairSymbols a := ⟨(r,.good),Or.inl (by nofun)⟩
    have hs : s∈PrintedForcedAlphabet T := ⟨hr,fun h=>(by cases h)⟩
    obtain ⟨p,hp⟩ := all hs
    have hx := ((printedPairSymbol_fibre N.schedule
      (printedReductionPair N (ActualPrefix M b) f red p) s).mp hp).1.2
    exact le_of_not_gt (fun h=>hx (common p.1.1 p.1.2 r h))
  let U := jointTailRank hu ⁻¹' T
  refine ⟨U,⟨(jointTailForced_level_iso hu T above).trans e⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact all (jointTailForced_up hu hp)

theorem shifted_joint_copy_colors {a b u₀ : Ordinal.{u}} (hu : u₀≤a)
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : 0<b)
    (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
    (red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y))
    (common : ∀ x y,ActualPrefix N u₀ (f x) (f y))
    {C : Type v} (default : C) (q : PrintedPairSymbols (a-u₀)→C) :
    ∃ U : Set (Rank (a-u₀)),Nonempty (U ≃o Rank b) ∧
      q '' PrintedForcedAlphabet U ⊆ range (shiftedJointSymbolColor hu default q ∘
        printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red) := by
  obtain ⟨U,e,forcing⟩ := shifted_joint_copy_forced_alphabet hu M N cb ca hb f mf red common
  refine ⟨U,e,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨z,hz⟩ := forcing ⟨p,hp,rfl⟩
  refine ⟨z,?_⟩
  change shiftedJointSymbolColor hu default q (printedPairSymbol N.schedule
    (printedReductionPair N (ActualPrefix M b) f red z))=q p
  rw [show printedPairSymbol N.schedule (printedReductionPair N (ActualPrefix M b) f red z)=
    jointTailSymbol hu p from hz,shiftedJointSymbolColor_read]

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.shifted_joint_copy_colors
