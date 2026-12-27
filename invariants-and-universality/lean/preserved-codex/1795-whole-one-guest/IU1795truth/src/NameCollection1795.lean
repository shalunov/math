import NameElements1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

structure Binary (B : Type u) [CompleteBooleanAlgebra B] where
  value : RelationValue B
  test : ∀ {M : Hull.{u}}, Scene M B → S.{u} → S.{u} → Prop
  valid : ∀ a b, ∀ᶠ M in club, ∀ (s : Scene M B) {x y}, Full.Ref s.m a x →
    Full.Ref s.m b y → (s.G.holds (value a b) ↔ test s x y)

def Selects (s : Scene M B) (p : S.{u} → S.{u} → Prop) :=
  ∀ u ∈ s.V, (∀ x ∈ u, ∃ y ∈ s.V, p x y) →
    ∃ v ∈ s.V, ∃ f ∈ s.V, SetFunction u v f ∧
      ∀ x ∈ u, ∀ y ∈ v, pairSet x y ∈ f → p x y

def Prepared (A : Name B) (R : RelationValue B) (M : Hull.{u}) :=
  Indexed A M ∧ Indexed (graphName A R) M ∧ Own M (graphName A R) ∧
  Own M (rangeName A R) ∧
  (∀ i : RangeIndex A, Has M i → Own M (A.item i.1) ∧ Own M (output A R i)) ∧
  ∀ i : A.idx, Has M i → ∀ y : Name B, Own M y →
    Own M (chosen R (A.item i) (R (A.item i) y))

theorem prepare (A : Name B) (R : RelationValue B) : ∀ᶠ M in club, Prepared A R M :=
  (indexedNames A).and ((indexedNames (graphName A R)).and ((own (graphName A R)).and
    ((own (rangeName A R)).and ((diagonalS fun i : RangeIndex A =>
      (own (A.item i.1)).and (own (output A R i))).and
      (diagonalS fun i => diagonal fun y => own (chosen R (A.item i) (R (A.item i) y)))))))

theorem changeRef {v : Name B} (r : Full.Ref s.m v a) (t : b.Equiv a) :
    Full.Ref s.m v b := ⟨r.choose,t.trans r.choose_spec⟩

/-- Set-sized collection from the ground name's actual index set and
the Boolean range. Uniformization uses the existing internal choice theorem. -/
theorem collecting (p : Binary B) :
    ∀ᶠ M in club, ∀ s : Scene M B, Selects s (p.test s) := by
  filter_upwards [diagonal fun a => prepare a p.value,
    diagonal fun a => diagonal fun b => p.valid a b,closedOps (B := B),trimLaw (B := B)]
    with M prep valid ops law s u hu all
  have c : Frame s.V s.m := ⟨s.same,ops⟩
  obtain ⟨A,r⟩ := s.rep hu
  obtain ⟨dom,edges,hg,hv,index,rep⟩ := prep A r.choose
  have g := Full.ref s.m hg
  have v := Full.ref s.m hv
  have read {a b : Name B} {x y : S.{u}} (l : Full.Ref s.m a x) (k : Full.Ref s.m b y) :=
    valid a l.choose b k.choose s l k
  have part (z) (hz : z ∈ collapse s.m.model.founded (value s.G _ hg)) :
      ∃ x ∈ u, ∃ y ∈ collapse s.m.model.founded (value s.G _ hv),
        z.Equiv (pairSet x y) := by
    obtain ⟨i,hi,t,l⟩ := edges s g z hz
    change RangeIndex A at i
    obtain ⟨a,b⟩ := index i hi
    have x := Full.ref s.m a
    have y := Full.ref s.m b
    exact ⟨_,element r i.1 (s.G.inf.mp t).1 x,_,element v i s.G.top y,
      l.choose_spec.trans (pairRef x y).choose_spec.symm⟩
  have total (x) (hx : x ∈ u) : ∃ y ∈ collapse s.m.model.founded (value s.G _ hv),
      pairSet x y ∈ collapse s.m.model.founded (value s.G _ hg) := by
    obtain ⟨i,hi,t,l⟩ := dom s r x hx
    obtain ⟨y,hy,u⟩ := all _ hx
    obtain ⟨b,k⟩ := s.rep hy
    let j : RangeIndex A := (i,p.value (A.item i) b)
    have o := Full.ref s.m (rep i hi b k.choose)
    refine ⟨_,element v j s.G.top o,element g j ?_ (pairRef l o)⟩
    apply s.G.meet t
    change s.G.holds (p.value (A.item i) (chosen p.value (A.item i) (p.value (A.item i) b)))
    rw [chosen_value p.value (A.item i) b]
    exact (read l k).mpr u
  obtain ⟨f,hf,fn,sub⟩ := chooseInternal c (law s.G) hu (s.internal v) (s.internal g)
    part total
  refine ⟨_,s.internal v,_,hf,fn,fun x _ y _ e => ?_⟩
  obtain ⟨i,hi,t,l⟩ := edges s g _ (PSet.subset_iff.mp sub e)
  change RangeIndex A at i
  obtain ⟨a,b⟩ := index i hi
  have eq := groundPair_inj (l.choose_spec.trans
    (pairRef (Full.ref s.m a) (Full.ref s.m b)).choose_spec.symm)
  exact (read (changeRef (Full.ref s.m a) eq.1)
    (changeRef (Full.ref s.m b) eq.2)).mp (s.G.inf.mp t).2

end IU1795.Forcing
end
