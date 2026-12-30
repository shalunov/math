import B2DualPlans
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

def domainAt (V : ZFCModel.{0}) (I F d i x : V.obj) :=
  ∃ j u, V.atPair I i j ∧ V.atPair F j u ∧ V.atPair d u x

theorem choiceRun.from_steps (m : V.Map I V.omega V.omega) (g : V.Map F V.omega D)
    (a : V.Map d D δ)
    (l : ∀ n, V.mem n V.omega → LeastLegal V R F (V.app P n) (V.app I n))
    (trans : ∀ n, V.mem n V.omega → V.isTrans (V.app d (V.app F (V.app I n))))
    (step : ∀ n, V.mem n V.omega →
      V.mem (V.app d (V.app F (V.app I n))) (V.app d (V.app F (V.app I (V.succ n))))) :
    choiceRun V R F P I d := by
  let b := fun n => V.app d (V.app F (V.app I n))
  have hit : ∀ i, V.mem i V.omega → domainAt V I F d i (b i) := by
    intro i v
    have k := m.2 _ v
    have y := g.2 _ k.1
    exact ⟨_,_,k.2,y.2,(a.2 _ y.1).2⟩
  have read : ∀ i x, domainAt V I F d i x → b i = x := by
    rintro i x ⟨j,u,r,s,t⟩
    unfold b
    rw [map_at m r,map_at g s,map_at a t]
  have h : ∀ j, V.mem j V.omega → ∀ i, V.mem i j → ∀ x y,
      domainAt V I F d i x → domainAt V I F d j y → V.mem x y := by
    refine V.induct (push I (push F (V.env d))) (fun s => ∀ i, V.mem i (s 0) →
      ∀ x y, domainAt V (s 1) (s 2) (s 3) i x → domainAt V (s 1) (s 2) (s 3) (s 0) y →
      V.mem x y) (by unfold domainAt; sets16410) ?_ ?_
    · exact fun i k => (V.laws.empty_spec i k).elim
    intro j w ih i p x y u v
    rw [← read _ _ v]
    rcases (V.mem_succ _ _).mp p with q|rfl
    · exact trans _ (V.laws.infinity.1.2 _ w) _ (step _ w) _ (ih _ q _ _ u (hit _ w))
    rw [← read _ _ u]
    exact step _ w
  exact ⟨m,l,fun i j w p => h _ w _ p _ _ (hit _ (V.omega_ord.1 _ w _ p)) (hit _ w)⟩


end IU13B2.Dyadic.InternalTree.Loom
