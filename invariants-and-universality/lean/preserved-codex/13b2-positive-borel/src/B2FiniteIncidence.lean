import B2RealizerStep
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

def wordIncidence (V : ZFCModel.{0}) (T f Z a b : V.obj) :=
  ∃ i W w u, V.mem i V.omega ∧ V.atPair T i W ∧ V.mem w W ∧ V.sub w f ∧
    u = V.ordered w a ∧ V.atPair Z u b

theorem wordIncidence.graph (V : ZFCModel.{0}) (T f Z D H : V.obj) :
    ∃ K, V.Rel D H K (wordIncidence V T f Z) := by
  exact V.relate D H (push V.omega (push T (push f (V.env Z))))
    (fun s => ∃ i W w u, V.mem i (s 2) ∧ V.atPair (s 3) i W ∧ V.mem w W ∧
      (∀ t, V.mem t w → V.mem t (s 4)) ∧ u = V.ordered w (s 0) ∧ V.atPair (s 5) u (s 1))
    (by sets16410)

theorem wordIncidence.read (m : V.Map T V.omega A) (l : levelTree V γ T) :
    wordIncidence V T f Z a b ↔
      ∃ i w, wordAt V γ T i w ∧ V.sub w f ∧ V.atPair Z (V.ordered w a) b := by
  constructor
  · rintro ⟨i,Y,w,u,h,p,j,k,rfl,b⟩
    rw [← map_at m p] at j
    exact ⟨i,w,⟨h,j,l.1 _ h _ j⟩,k,b⟩
  rintro ⟨i,w,⟨h,j,_⟩,k,t⟩
  exact ⟨i,_,w,_,h,(m.2 _ h).2,j,k,rfl,t⟩

theorem words_on_branch (fm : V.Map f V.omega γ) (l : wordAt V γ T i a) (u : V.sub a f)
    (r : wordAt V γ T j b) (v : V.sub b f) (p : V.mem i j) : V.sub a b := by
  intro z h
  obtain ⟨k,w,rfl⟩ := l.2.2.1 _ h
  have y := (r.2.2.2 _ (V.omega_ord.2.1 _ r.1 _ p _ w)).2
  have eq : V.app a k = V.app b k :=
    (map_at fm (u _ h)).symm.trans (map_at fm (v _ y))
  rw [eq]
  exact y


end IU13B2.Dyadic.InternalTree.Loom
