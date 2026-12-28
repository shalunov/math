import LoomDependencies
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}
variable {T₁ π₀ Z J : V.obj} {forms : List Formula}

theorem value_transfer (it : Iteration V P L T D₀) (h : Network V ζ Γ P b X Y T₁ S)
    (o : V.Onto b V.omega A) (u : ∀ p ∈ I, V.mem p A)
    {F r : E.obj} (i₀ : V.mem i V.omega) (a₀ : V.mem a V.omega) (q : V.mem (V.app b i) P)
    (z : V.atPair (V.app b i) (V.app b a) x) (w : Transport e (Stream V b I) (SetOf E F)) :
    Values E E.omega (e.j T₁) (e.j i) (e.j a) F r ↔
      Decoded V e I ζ Γ (V.app b a) x r := by
  have row (n) (n₀ : V.mem n V.omega) :
      (∃ j, E.mem j F ∧ Wire E (e.j T₁) (e.j i) (e.j a) (e.j n) j) ↔
        ∃ p ∈ I, Yes V ζ Γ (V.app b a) x n p := by
    constructor
    · rintro ⟨j,l,k⟩
      obtain ⟨j',⟨v,d⟩,rfl⟩ := (w.2 _).mp l
      obtain ⟨y,b,r⟩ := (h.2.2.1 _ _ _ _ i₀ a₀ n₀ v).mp ((wire_up e _ _ _ _ _).mp k)
      obtain rfl := ((it.conditions _).mp q).1.2.1 _ _ _ z b
      exact ⟨_,d,r⟩
    rintro ⟨p,y,l⟩
    obtain ⟨j,k,rfl⟩ := o p (u _ y)
    exact ⟨_,(w.member _).mpr ⟨k,y⟩,(wire_up e _ _ _ _ _).mpr
      ((h.2.2.1 _ _ _ _ i₀ a₀ n₀ k).mpr ⟨_,z,l⟩)⟩
  constructor
  · rintro ⟨r₀,r₁⟩
    exact ⟨(E.laws.power_spec _ _).mpr r₀,fun _ n =>
      (r₁ _ ((digit e _).mpr ⟨_,n,rfl⟩)).trans (row _ n)⟩
  rintro ⟨r₀,r₁⟩
  refine ⟨(E.laws.power_spec _ _).mp r₀,?_⟩
  intro n l
  obtain ⟨_,n₀,rfl⟩ := (digit e _).mp l
  exact (r₁ _ n₀).trans (row _ n₀).symm

theorem column_transfer (m : V.Map b V.omega A) (a₀ : V.mem a V.omega)
    {g t : E.obj} (f : E.Map g (e.j V.omegaTwo) (C E))
    (l : TapeOf E (e.j π) (e.j b) g t) (d : V.mem (V.app b a) V.omegaTwo) :
    Column E E.omega (e.j π) t (e.j a) (E.app g (e.j (V.app b a))) := by
  have k := (e.mem _ _).mpr d
  refine ⟨(E.laws.power_spec _ _).mp (f.2 _ k).1,?_⟩
  intro n i
  rw [l _ _ _ ((e.graph _ _ _).mpr (m.2 _ a₀).2) i]
  exact ⟨fun j => ⟨_,(f.2 _ k).2,j⟩,fun ⟨_,u,v⟩ => (map_at f u).symm ▸ v⟩

end IU13B2.Dyadic.InternalTree.Loom
