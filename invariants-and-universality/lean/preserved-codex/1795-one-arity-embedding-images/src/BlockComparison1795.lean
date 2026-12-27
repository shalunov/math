import SelectedTest1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {n : ℕ} {p : Fin n ≃ I} {C : ResultCode M V κ Rl}
variable {clock : Clock (segment M ℵ₀)} {j : ℕ}

/-- The two supplied block inequalities, expressed only in terms of
table bits, actual guest sums, and strict dyadic cuts of their sizes. -/
def Bounds (M : Hull.{u}) (X : I → Type u) (p : Fin n ≃ I) (clock : Clock (segment M ℵ₀))
    (j : ℕ) (g : Raw.{u}) (A table Rl ν : S.{u}) :=
  ∀ x : Tuple (Axes X M), ∀ y ∈ Rl, pairSet (key M (coord X (forget X x))) y ∈ table →
    ∀ k ∈ segment M ℵ₀, ∀ z, sumAt g M X p A x k z → ∀ t, pairSet z t ∈ ν →
      (k ∈ y → rad clock 1 j ∈ t) ∧ (k ∉ y → rad clock 1 0 ∉ t)

omit [Nontrivial I] in
theorem readBit (win : Window C H clock d h f E ν Z i a j)
    (wt : Gauge V g δ Z ν) (img : WordImages H M X p h g d P A E F)
    (x₀ : Tuple (Axes X M)) (hk : k ∈ segment M ℵ₀)
    (sum : sumAt g M X p A x₀ k z) (value : pairSet z t ∈ ν)
    (act : H.actual h F k (IU1795.Ordinary.slot X M x₀) (List.ofFn p) w)
    (yes : k ∈ y → rad clock 1 j ∈ t) (no : k ∉ y → rad clock 1 0 ∉ t) :
    k ∈ y ↔ pairSet (pairSet h a) w ∈ f :=
  win.bit wt ((img.read x₀ k hk z sum w).mp act) value yes no

/-- A failed norm comparison on a concrete original tuple and time.
The actual host word, the guest sum, its image edge and its value
all use the same witnesses as the disagreement. -/
def Failure (H : Hosts V) (M : Hull.{u}) (X : I → Type u) (p : Fin n ≃ I)
    (clock : Clock (segment M ℵ₀)) (j : ℕ) (g : Raw.{u})
    (h a f F E A table Rl ν : S.{u}) :=
  ∃ x : Tuple (Axes X M), ∃ y ∈ Rl, pairSet (key M (coord X (forget X x))) y ∈ table ∧
    ∃ k ∈ segment M ℵ₀, ∃ u ∈ H.pool, H.pt h u ∧
      H.actual h F k (IU1795.Ordinary.slot X M x) (List.ofFn p) u ∧
      ¬(k ∈ y ↔ accepts f h a u) ∧ ∃ z ∈ g.X, sumAt g M X p A x k z ∧
        pairSet z u ∈ E ∧ ∃ t, pairSet z t ∈ ν ∧
          ((k ∈ y ∧ rad clock 1 j ∉ t) ∨ (k ∉ y ∧ rad clock 1 0 ∈ t))

theorem failureOfDisagreement (win : Window C H clock d h f E ν Z i a j)
    (wt : Gauge V g δ Z ν) (img : WordImages H M X p h g d P A E F)
    (bad : H.disagreement h a f F table X M p Rl) :
    Failure H M X p clock j g h a f F E A table Rl ν := by
  obtain ⟨x₀,y,hy,e,k,hk,u,hu,pu,act,ne⟩ := bad
  obtain ⟨z,hz,sum,_⟩ := img.total x₀ k hk
  have edge := (img.read x₀ k hk z sum u).mp act
  obtain ⟨t,_,value⟩ := (wt.graph.1.2 z hz).1
  refine ⟨x₀,y,hy,e,k,hk,u,hu,pu,act,ne,z,hz,sum,edge,t,value,?_⟩
  by_cases bit : k ∈ y
  · exact .inl ⟨bit,fun lt => ne ⟨fun _ => win.marked wt edge value lt,fun _ => bit⟩⟩
  right
  refine ⟨bit,?_⟩
  by_contra ge
  exact ne ⟨fun b => (bit b).elim,fun b => (win.unmarked wt edge value ge b).elim⟩

theorem Failure.not_bounds (bad : Failure H M X p clock j g h a f F E A table Rl ν) :
    ¬Bounds M X p clock j g A table Rl ν := by
  intro bound
  obtain ⟨x₀,y,hy,e,k,hk,_,_,_,_,_,z,_,sum,_,t,value,err⟩ := bad
  obtain ⟨yes,no⟩ := bound x₀ y hy e k hk z sum t value
  rcases err with ⟨bit,ge⟩ | ⟨bit,lt⟩
  · exact ge (yes bit)
  exact no bit lt

end IU1795.Ordinary.Images
end
