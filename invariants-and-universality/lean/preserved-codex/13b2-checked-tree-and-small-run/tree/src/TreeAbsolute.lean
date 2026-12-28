import TreeRunReader
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

variable {M : ZFCModel.{0}} {I : Set V.obj} {J : Set M.obj}
variable (e : Inclusion V M) {Z : V.obj}

def Transport (e : Inclusion V M) (I : Set V.obj) (J : Set M.obj) :=
  (∀ i ∈ I, V.mem i V.omega) ∧ ∀ j, j ∈ J ↔ ∃ i ∈ I, e.j i = j

theorem digit (i : M.obj) : M.mem i M.omega ↔ ∃ j, V.mem j V.omega ∧ e.j j = i := by
  rw [←e.natural,e.members]

theorem bit (i j : V.obj) : Bit M (e.j π) (e.j r) (e.j i) (e.j j) ↔ Bit V π r i j := by
  unfold Bit
  simp only [address_iff,←e.ordered]
  constructor
  · rintro ⟨v,k,l⟩
    obtain ⟨x,m,rfl⟩ := (e.members _ _).mp k
    exact ⟨_,m,(e.graph _ _ _).mp l⟩
  exact fun ⟨v,k,l⟩ => ⟨_,(e.mem _ _).mpr k,(e.graph _ _ _).mpr l⟩

variable {e}

theorem Transport.member (w : Transport e I J) (i : V.obj) : e.j i ∈ J ↔ i ∈ I := by
  rw [w.2]
  exact ⟨fun ⟨_,v,d⟩ => e.inj _ _ d ▸ v,fun v => ⟨_,v,rfl⟩⟩

theorem Transport.scan (w : Transport e I J) (i : V.obj) :
    Scan M (e.j π) (e.j r) J (e.j i) ↔ Scan V π r I i := by
  constructor
  · rintro ⟨j,h,t⟩
    obtain ⟨n,b,rfl⟩ := (w.2 _).mp h
    exact ⟨_,b,(bit e _ _).mp t⟩
  rintro ⟨j,h,t⟩
  exact ⟨_,(w.member _).mpr h,(bit e _ _).mpr t⟩

theorem Transport.accept (w : Transport e I J) :
    Accept M (e.j π) (e.j d) (e.j r) J ↔ Accept V π d r I := by
  constructor
  · exact fun h _ m => (w.scan _).mp (h _ ((e.mem _ _).mpr m))
  intro h j m
  obtain ⟨i,l,rfl⟩ := (e.members _ _).mp m
  exact (w.scan _).mpr (h _ l)

theorem Transport.shorts (w : Transport e I J) :
    Transport e (Shorter V π X Z I) (Shorter M (e.j π) (e.j X) (e.j Z) J) := by
  refine ⟨fun _ k => k.1,?_⟩
  intro i
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨k,b,rfl⟩ := (digit e _).mp u
    refine ⟨k,⟨b,(e.mem _ _).mp v,?_⟩,rfl⟩
    intro j l m
    exact (w.member _).mp (h _ ((digit e _).mpr ⟨_,l,rfl⟩) ((bit e _ _).mpr m))
  rintro ⟨k,⟨b,v,h⟩,rfl⟩
  refine ⟨(digit e _).mpr ⟨_,b,rfl⟩,(e.mem _ _).mpr v,?_⟩
  intro j l m
  obtain ⟨i,z,rfl⟩ := (digit e _).mp l
  exact (w.member _).mpr (h _ z ((bit e _ _).mp m))
end Reading

end IU13B2.Dyadic.InternalTree
