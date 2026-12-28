import ShuttlePinAdvance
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem Pinned.crossing {Y' : E.obj} (t : Pinned V X R K J f T L)
    (b : Solved E (e.j X) (e.j R) (e.j K) (e.j J) Y') :
    ∃ g, Branch V T L g := by
  by_contra h
  obtain ⟨A,g,a,v⟩ := (ranking V T L).mp h
  obtain ⟨D,d⟩ := E.cut (e.j A) (push (e.j T) (push (e.j g) (E.env Y')))
    (fun s => ∃ p n F, E.mem p (s 1) ∧ E.atPair (s 2) p (s 0) ∧
      p = E.ordered n F ∧ E.sub F (s 3)) (by unfold IU16410.Sets.sub; int16410)
  change ∀ z, E.mem z D ↔ E.mem z (e.j A) ∧ ∃ p n F, E.mem p (e.j T) ∧
    E.atPair (e.j g) p z ∧ p = E.ordered n F ∧ E.sub F Y' at d
  have inside {n F} (l : CheckedTo V X R K J f n F)
      (m : ∀ x, V.mem x F → E.mem (e.j x) Y') :
      E.mem (e.j (V.app g (V.ordered n F))) D := by
    obtain ⟨u,k⟩ := a.2 _ (t.node l)
    refine (d _).mpr ⟨(e.mem _ _).mpr u,_,_,_,(e.mem _ _).mpr (t.node l),
      (pin_edge _ _ _ _).mpr k,e.ordered _ _,?_⟩
    intro x i
    obtain ⟨y,r,rfl⟩ := (e.members _ _).mp i
    exact m _ r
  have empty (x) (u : V.mem x V.empty) : E.mem (e.j x) Y' := (V.laws.empty_spec _ u).elim
  have start : CheckedTo V X R K J f V.empty V.empty :=
    ⟨V.laws.infinity.1.1,pin_choices b empty,fun _ _ _ _ u => (V.laws.empty_spec _ u).elim⟩
  obtain ⟨z,j,min⟩ := E.laws.foundation _ (nonempty_set (inside start empty))
  obtain ⟨_,p,n,F,l,k,c,r⟩ := (d z).mp j
  obtain ⟨p,l₀,rfl⟩ := (e.members _ _).mp l
  obtain ⟨n',F',rfl,q⟩ := (t.nodes _).mp l₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) ((e.ordered _ _).symm.trans c)
  obtain ⟨H,i,u,m⟩ := t.advance b (fun _ w => r _ ((e.mem _ _).mpr w)) q
  have eq := map_at (lift_map e a) k
  rw [lift_app e a (t.node q)] at eq
  apply min _ _ (inside i m)
  rw [←eq,e.mem]
  exact v _ _ (t.node q) (t.node i) (t.step q i u)

end IU13B2.Dyadic.InternalTree.Loom
