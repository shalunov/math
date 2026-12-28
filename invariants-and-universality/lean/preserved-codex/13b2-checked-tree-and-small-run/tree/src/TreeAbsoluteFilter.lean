import TreeAbsolute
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
variable {e : Inclusion V M} {Z : V.obj}

theorem Transport.pass (w : Transport e I J) :
    Pass M (e.j π) (e.j d) (e.j r) (e.j X) (e.j Y) J ↔ Pass V π d r X Y I := by
  constructor
  · rintro ⟨u,⟨j,m⟩,l,p,k⟩
    obtain ⟨i,b,rfl⟩ := (w.2 _).mp m
    refine ⟨fun _ g => ⟨w.1 _ g,(e.mem _ _).mp (u _ ((w.member _).mpr g)).2⟩,
      ⟨_,b⟩,?_,?_,w.accept.mp k⟩
    · intro i h j v t z
      exact (w.member _).mp (l _ ((w.member _).mpr h) _
        ((digit e _).mpr ⟨_,v,rfl⟩) ((e.mem _ _).mpr t) ((bit e _ _).mpr z))
    intro i h j t
    obtain ⟨_,y,v,k⟩ := p _ ((w.member _).mpr h) _ ((w.member _).mpr t)
    obtain ⟨n,a,rfl⟩ := (w.2 _).mp y
    exact ⟨n,a,(bit e _ _).mp v,(bit e _ _).mp k⟩
  rintro ⟨u,⟨j,m⟩,l,p,k⟩
  refine ⟨?_,⟨_,(w.member _).mpr m⟩,?_,?_,w.accept.mpr k⟩
  · intro i h
    obtain ⟨a,b,rfl⟩ := (w.2 _).mp h
    exact ⟨(digit e _).mpr ⟨_,w.1 _ b,rfl⟩,(e.mem _ _).mpr (u _ b).2⟩
  · intro i h j v t z
    obtain ⟨a,b,rfl⟩ := (w.2 _).mp h
    obtain ⟨n,c,rfl⟩ := (digit e _).mp v
    exact (w.member _).mpr (l _ b _ c ((e.mem _ _).mp t) ((bit e _ _).mp z))
  intro i h j t
  obtain ⟨a,b,rfl⟩ := (w.2 _).mp h
  obtain ⟨n,c,rfl⟩ := (w.2 _).mp t
  obtain ⟨_,y,v,k⟩ := p _ b _ c
  exact ⟨_,(w.member _).mpr y,(bit e _ _).mpr v,(bit e _ _).mpr k⟩

def SetOf (V : ZFCModel.{0}) (x : V.obj) : Set V.obj := {i | V.mem i x}

theorem shorten_real (V : ZFCModel.{0}) (π X Z t : V.obj) :
    ∃ r, V.mem r (C V) ∧ SetOf V r = Shorter V π X Z (SetOf V t) := by
  obtain ⟨r,c⟩ := V.cut V.omega (push π (push X (push Z (push t (V.env V.omega))))) (fun s =>
    V.mem (s 0) (s 2) ∧ ∀ j, V.mem j (s 5) → Bit V (s 1) (s 3) (s 0) j → V.mem j (s 4))
    (by unfold Bit Address; int16410)
  exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ h => ((c _).mp h).1),Set.ext c⟩

theorem scan_real (V : ZFCModel.{0}) (π v t : V.obj) :
    ∃ r, V.mem r (C V) ∧ ∀ i, V.mem i V.omega →
      (V.mem i r ↔ Scan V π v (SetOf V t) i) := by
  obtain ⟨r,c⟩ := V.cut V.omega (push π (push v (V.env t))) (fun s =>
    ∃ j, V.mem j (s 3) ∧ Bit V (s 1) (s 2) (s 0) j)
    (by unfold Bit Address; int16410)
  exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ h => ((c _).mp h).1),
    fun i m => (c i).trans ⟨And.right,fun x => ⟨m,x⟩⟩⟩
end Reading

end IU13B2.Dyadic.InternalTree
