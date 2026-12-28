import RiseRoute
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}


def ClosedDomains (V : ZFCModel.{0}) (P A : V.obj) :=
  ∀ p x, V.mem p P → V.mem p A → support V p x → V.mem x A

def ClosedNext (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ x, V.mem x V.omegaTwo → V.mem x A → V.mem (V.succ x) A

def NoLast (V : ZFCModel.{0}) (J : V.obj) :=
  ∀ x, V.mem x J → V.mem (V.succ x) J

theorem omega_split (l : V.mem n V.omega) :
    n = V.empty ∨ ∃ i, V.mem i V.omega ∧ n = V.succ i := by
  refine V.induct (push V.empty (V.env V.omega))
    (fun e => e 0 = e 1 ∨ ∃ i, V.mem i (e 2) ∧ e 0 = V.succ i)
    (by apply ZFCModel.D.either; · int16410
        apply ZFCModel.D.some; apply ZFCModel.D.both; · int16410
        apply ZFCModel.D.succEq)
    (.inl rfl) (fun _ a _ => .inr ⟨_,a,rfl⟩) n l

theorem crossing (it : Iteration V P L T D₀) (s : V.sub J V.omegaTwo)
    (c : ClosedNext V A) (d : NoLast V J) (v : V.Onto w V.omega A)
    (t : Trail V P L A J w f g h B) (m₀ : V.mem m V.omega)
    (x₀ : V.mem x J) (x₁ : V.mem x A) (l : ¬ V.mem x (V.app f m)) :
    ∃ k, V.mem k V.omega ∧ V.sub m k ∧ V.sub (V.app f k) x ∧ V.mem x (V.app f (V.succ k)) := by
  obtain ⟨i,a,b⟩ := v _ (c _ (s _ x₀) x₁)
  have z := (t.step _ a).2.1
  rw [b] at z
  have e := z (d _ x₀) _ ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨X,p⟩ := V.cut V.omega (push f (V.env x))
    (fun y => ∃ r, V.atPair (y 1) (y 0) r ∧ V.mem (y 2) r) (by int16410)
  have entry (n) : V.mem n X ↔ V.mem n V.omega ∧ V.mem x (V.app f n) := by
    rw [p]
    exact ⟨fun ⟨h,_,j,k⟩ => ⟨h,by rw [map_at t.times (x := n) j]; exact k⟩,fun ⟨h,k⟩ => ⟨h,_,(t.times.2 _ h).2,k⟩⟩
  obtain ⟨n,h₀,min⟩ := V.laws.foundation X
    (nonempty_set ((entry _).mpr ⟨V.laws.infinity.1.2 _ a,e⟩))
  obtain ⟨n₀,y⟩ := (entry n).mp h₀
  have mn : V.mem m n := by
    rcases V.omega_ord.2.2 _ _ m₀ n₀ with rfl|i'|i'
    · exact (l y).elim
    · exact i'
    exact (l ((along it t m₀ i').1 _ y)).elim
  rcases omega_split n₀ with rfl|⟨k,k₀,rfl⟩
  · exact (V.laws.empty_spec _ mn).elim
  have mk : V.sub m k := ((V.mem_succ _ _).mp mn).elim (V.omega_ord.2.1 _ k₀ _) (fun a => a ▸ refl _)
  refine ⟨_,k₀,mk,?_,y⟩
  have o := V.laws.omegaTwo_spec.1.1
  rcases o.2.2 _ _ (t.times.2 _ k₀).1 (s _ x₀) with j|j|j
  · rw [j]; exact refl _
  · exact o.2.1 _ (s _ x₀) _ j
  exact (min k ((V.mem_succ _ _).mpr (.inr rfl)) ((entry _).mpr ⟨k₀,j⟩)).elim

end IU13B2.Dyadic.InternalTree.Rise
