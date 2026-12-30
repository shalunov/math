import B2OverlapConstant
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
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

theorem read_ordinal_rows (m : V.Map F V.omega X)
    (p : ∀ n, V.mem n V.omega → V.Map (V.app F n) n γ)
    (s : ∀ n, V.mem n V.omega → V.sub (V.app F n) (V.app F (V.succ n))) :
    ∃ f, V.Map f V.omega γ ∧ ∀ n, V.mem n V.omega → V.sub (V.app F n) f := by
  obtain ⟨_,r⟩ := V.relate V.omega γ (V.env F)
    (fun s => ∃ j b, (∀ z, V.mem z j ↔ V.mem z (s 0) ∨ z = s 0) ∧
      V.atPair (s 2) j b ∧ V.atPair b (s 0) (s 1)) (by sets16410)
  obtain ⟨f,t,u⟩ := select r (by
    intro i h
    have k := V.laws.infinity.1.2 i h
    obtain ⟨b,c⟩ := (p _ k).2 i ((V.mem_succ _ _).mpr (.inr rfl))
    exact ⟨_,b,_,_,fun z => V.mem_succ i z,(m.2 _ k).2,c⟩)
  refine ⟨f,t,?_⟩
  intro n w z e
  obtain ⟨i,l,rfl⟩ := (p n w).1 _ e
  have h := V.omega_ord.1 _ w _ l
  have init : V.atPair (V.app F (V.succ i)) i (V.app f i) := by
    obtain ⟨j,b,q,g,d⟩ := u i h
    have v := V.laws.ext j (V.succ i) (fun z => (q _).trans (V.mem_succ i z).symm)
    rw [←v,map_at m g]
    exact d
  obtain ⟨A,a⟩ := V.cut V.omega (push F (push i (V.env (V.app f i))))
    (fun s => ∃ w, V.atPair (s 1) (s 0) w ∧ V.atPair w (s 2) (s 3)) (by sets16410)
  have q (j) (k : V.mem j V.omega) :
      V.mem j A ↔ V.atPair (V.app F j) i (V.app f i) := by
    rw [a]
    exact ⟨fun ⟨_,_,d,g⟩ => (map_at m d).symm ▸ g,fun g => ⟨k,_,(m.2 _ k).2,g⟩⟩
  have step (j) (k : V.mem j V.omega) (b : V.mem i j) :
      V.mem j A ↔ V.mem (V.succ j) A := by
    rw [q _ k,q _ (V.laws.infinity.1.2 _ k)]
    refine ⟨s _ k _,fun d => ?_⟩
    have g := ((p _ k).2 _ b).2
    have a₀ := p _ (V.laws.infinity.1.2 _ k)
    have eq := (map_at a₀ (s _ k _ g)).symm.trans (map_at a₀ d)
    rw [←eq]
    exact g
  have v := (q _ w).mp ((after_position l w step).mpr ((q _ (V.laws.infinity.1.2 _ h)).mpr init))
  rw [map_at (p _ w) v]
  exact (t.2 _ h).2

end IU13B2.Dyadic.InternalTree.Loom
