import OrdinalAxis1796

noncomputable section
namespace IU1796.ReverseGraphs
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.OrdinaryGroups IU1796.WordHost
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u v w
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
  {m : Interpretation G K fixedTheta}

variable {τ : Ordinal.{u}} {F : SetObj.{u}} {Y : Trace M τ.ToType → SetObj.{u}}

/-- The second component is internal because the ordinary Kuratowski pair is
a member of an internal relation. No separate internality assumption on the
values of the external indexing function is needed. -/
theorem value_inside (l : Linked H m) (hF : F ∈ extension H)
    {x y : SetObj.{u}} (p : pairSet x y ∈ F) : y ∈ extension H := by
  have step : ({x,y} : SetObj.{u}) ∈ pairSet x y :=
    PSet.mem_pair.mpr (Or.inr (.refl _))
  exact l.down (l.down (l.down hF p) step) (PSet.mem_pair.mpr (Or.inr (.refl _)))

/-- One name for the given ordinary graph, with its actual ordinal keys.
Each value is unique in the quotient of owned names. -/
theorem graph_list (l : Linked H m) (a : Axis M τ) (hF : F ∈ extension H)
    (e : Edges F (ordinalKey M τ) Y) :
    ∃ A : W.{u}, F.Equiv (OrdinaryGroups.read H A) ∧ OrdList G τ A ∧
      ∀ i : Trace M τ.ToType, ∀ x : W.{u}, Own M x →
        (G.holds (itemAt A i.val x) ↔ (OrdinaryGroups.read H x).Equiv (Y i)) := by
  obtain ⟨A,o,r⟩ := (l.toChart.range l.code l.read l.faithful F).mp hF
  have k := key_distinct l a
  have entry (i : Trace M τ.ToType) (x : W.{u}) (hx : Own M x) :
      G.holds (itemAt A i.val x) ↔ (OrdinaryGroups.read H x).Equiv (Y i) :=
    (ordinal_at l a i.property o hx).symm.trans
      ((PSet.Mem.congr_right r).symm.trans (e.read k i (OrdinaryGroups.read H x)))
  refine ⟨A,r,⟨o,fun i hi => ?_⟩,entry⟩
  let j : Trace M τ.ToType := ⟨i,hi⟩
  have inside := value_inside l hF ((e.read k j (Y j)).mpr (.refl _))
  obtain ⟨y,hy,q⟩ := (l.toChart.range l.code l.read l.faithful (Y j)).mp inside
  exact ⟨y,hy,(entry j y hy).mpr q.symm,fun z hz p =>
    (equal l hy hz).mp (q.symm.trans ((entry j z hz).mp p).symm)⟩

/-- Return both the ordinal name A and the name L with Raw.read keys.
The last two equivalences recover equality and membership for every owned
point in the same extension. -/
theorem graph_readback (l : Linked H m) (a : Axis M τ)
    (c : ChangeKeys G τ) (k : Access G τ.ToType)
    (hF : F ∈ extension H) (e : Edges F (ordinalKey M τ) Y) :
    ∃ A L : W.{u}, F.Equiv (OrdinaryGroups.read H A) ∧ OrdList G τ A ∧
      Own M L ∧ IU1794.Extension.Reads G τ.ToType L ∧
      ∀ i : Trace M τ.ToType, Own M (Raw.read L i.val) ∧
        (OrdinaryGroups.read H (Raw.read L i.val)).Equiv (Y i) ∧
        (∀ x : W.{u}, Own M x → (Same G (Raw.read L i.val) x ↔ (OrdinaryGroups.read H x).Equiv (Y i))) ∧
        ∀ x : W.{u}, Own M x → (In G x (Raw.read L i.val) ↔ OrdinaryGroups.read H x ∈ Y i) := by
  obtain ⟨A,r,b,t⟩ := graph_list l a hF e
  obtain ⟨L,o,v,w⟩ := c.1 A b
  refine ⟨A,L,r,b,o,v,fun i => ?_⟩
  obtain ⟨y,hy,p,_⟩ := b.2 i.val i.property
  have h := (k.read _ o _ i.property).1
  have s := w i.val i.property y hy p
  have q := (t i y hy).mp p
  have u := ((equal l h hy).mpr s).trans q
  refine ⟨h,u,fun x hx => ?_,fun x hx => ?_⟩
  · exact ⟨fun eq => ((equal l h hx).mpr eq).symm.trans u,
      fun eq => w _ i.property x hx ((t i x hx).mpr eq)⟩
  · have z : In G x (Raw.read L i.val) ↔ In G x y :=
      ⟨fun g => In.move g (reflexive G x) s,fun g => In.move g (reflexive G x) s.symm⟩
    exact z.trans ((member l hx hy).symm.trans (PSet.Mem.congr_right q))

/-- All three closure statements are established on a club for the fixed
ordinal. This does not require the hull to contain arbitrary sequences. -/
theorem graph_closure (τ : Ordinal.{u}) :
    ∀ᶠ M in club, Axis M τ ∧
      ∀ G : Generic M C.{u}, ChangeKeys G τ ∧ Access G τ.ToType := by
  filter_upwards [axis τ, change_keys τ, access (B := C.{u}) τ.ToType] with M a c k
  exact ⟨a,fun G => ⟨c G,k G⟩⟩

end IU1796.ReverseGraphs
