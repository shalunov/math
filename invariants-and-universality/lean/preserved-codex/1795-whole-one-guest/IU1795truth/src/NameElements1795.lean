import ClarksonReading1795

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

def Indexed (A : Name B) (M : Hull.{u}) :=
  ∀ (s : Scene M B) {u : S.{u}}, Full.Ref s.m A u →
    ∀ x ∈ u, ∃ i : A.idx, Has M i ∧ s.G.holds (A.weight i) ∧ Full.Ref s.m (A.item i) x

theorem indexedNames (A : Name B) : ∀ᶠ M in club, Indexed A M := by
  have e (v : Name B) := Truth.someS (fun i : A.idx =>
    (Truth.atom (A.weight i)).and (Truth.atom (beq v (A.item i))))
  unfold Truth at e
  filter_upwards [diagonal e,diagonalS fun i => own (A.item i)] with M h l s u r x hx
  obtain ⟨v,p⟩ := s.rep (s.down (s.internal r) hx)
  obtain ⟨i,hi,w,f⟩ := (h v p.choose s.G).mp ((Full.member s.m p r).mpr hx)
  have t := Full.ref s.m (l i hi)
  refine ⟨i,hi,w,?_⟩
  exact ⟨t.choose,((eqRef p t).mp f).trans t.choose_spec⟩

theorem element {A : Name B} {u x : S.{u}} (r : Full.Ref s.m A u) (i : A.idx)
    (w : s.G.holds (A.weight i)) (t : Full.Ref s.m (A.item i) x) : x ∈ u := by
  apply (Full.member s.m t r).mp
  exact s.G.mono (le_iSup_of_le i (le_inf le_rfl
    (show A.weight i ≤ beq (A.item i) (A.item i) by rw [beq_refl]; exact le_top))) w

/-- Only one name per realized Boolean value is needed in a fiber,
even when the domain of quantification has unbounded rank. -/
abbrev RangeIndex (A : Name B) := A.idx × B
abbrev RelationValue (B : Type u) [CompleteBooleanAlgebra B] := Name B → Name B → B

open scoped Classical
def chosen (R : RelationValue B) (x : Name B) (p : B) : Name B :=
  if h : ∃ y, R x y = p then h.choose else x

theorem chosen_value (R : RelationValue B) (x y : Name B) :
    R x (chosen R x (R x y)) = R x y := by
  have h : ∃ z, R x z = R x y := ⟨y,rfl⟩
  rw [chosen,dite_eq_left h]
  exact h.choose_spec

def output (A : Name B) (R : RelationValue B) (i : RangeIndex A) :=
  chosen R (A.item i.1) i.2

def rangeName (A : Name B) (R : RelationValue B) : Name B :=
  .sup (RangeIndex A) (output A R) (fun _ => ⊤)

def graphName (A : Name B) (R : RelationValue B) : Name B :=
  .sup (RangeIndex A) (fun i => Name.pair (A.item i.1) (output A R i))
    (fun i => A.weight i.1 ⊓ R (A.item i.1) (output A R i))

end IU1795.Forcing
end
