import B2CutRules
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {s₀ : SharpTruthFrame V X B} {g₀ : V.obj} {a₀ b₀ i₀ t₀ j₀ : Nat}

theorem cutProgram.inside (p : cutProgram V P e k) (s : markedFrame V s₀)
    (g : V.mem g₀ s₀.E) :
    readsMark V e k s₀.S g₀ 2 ↔ ∀ y, V.mem y X → V.mem y B → V.mem y (V.app g₀ V.empty) := by
  refine (p.steps s g).2.2.1.trans ⟨?_,?_⟩
  · intro q y l m
    obtain ⟨b,t,h⟩ := s₀.closure _ _ g l
    have u := (p.steps s t).2.2.2.mp (q _ _ l t h)
    have a := s₀.env _ t
    rw [map_at a h.1,map_at a (h.2 _ _ _ V.laws.infinity.1.1 rfl
      ((s₀.env _ g).2 _ V.laws.infinity.1.1).2)] at u
    exact u m
  intro q y b l m h
  apply (p.steps s m).2.2.2.mpr
  have a := s₀.env _ m
  rw [map_at a h.1,map_at a (h.2 _ _ _ V.laws.infinity.1.1 rfl
    ((s₀.env _ g).2 _ V.laws.infinity.1.1).2)]
  exact q _ l

theorem cutProgram.outside (p : cutProgram V P e k) (s : markedFrame V s₀)
    (g : V.mem g₀ s₀.E) :
    readsMark V e k s₀.S g₀ 0 ↔ ¬∃ z, V.mem z X ∧ ∀ y, V.mem y X → V.mem y B → V.mem y z := by
  refine (p.steps s g).1.trans ⟨?_,?_⟩
  · rintro q ⟨z,v,u⟩
    obtain ⟨b,t,h⟩ := s₀.closure _ _ g v
    have r := (p.steps s t).2.1.mp (q _ _ v t h)
    apply r
    apply (p.inside s t).mpr
    rw [map_at (s₀.env _ t) h.1]
    exact u
  intro q z b v t h
  apply (p.steps s t).2.1.mpr
  intro u
  have w := (p.inside s t).mp u
  rw [map_at (s₀.env _ t) h.1] at w
  exact q ⟨z,v,w⟩

theorem constant_assignment (h : V.mem x X) :
    ∃ g, V.Map g V.omega X ∧ V.app g V.empty = x := by
  obtain ⟨R,r⟩ := V.relate V.omega X (V.env x) (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨g,m,q⟩ := select r (fun _ _ => ⟨x,h,rfl⟩)
  exact ⟨g,m,q _ V.laws.infinity.1.1⟩


end IU13B2.Dyadic.InternalTree.Loom
