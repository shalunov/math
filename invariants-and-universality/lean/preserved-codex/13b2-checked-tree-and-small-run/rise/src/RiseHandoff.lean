import RiseTrail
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

def Handoff (V : ZFCModel.{0}) (L i b F j q U : V.obj) :=
  V.sub i j ∧ Bank13B2.Prefix V q i b ∧ Carries V L F U

theorem join_handoff (it : Iteration V P L T D₀) (l : Tile V P L A J i b F)
    (m : Tile V P L A J j q U) (n : Tile V P L A J k r X)
    (a₀ : Handoff V L i b F j q U) (a₁ : Handoff V L j q U k r X) :
    Handoff V L i b F k r X := by
  refine ⟨down a₀.1 a₁.1,(Bank13B2.shorten a₁.2.1 a₀.1).mp a₀.2.1,?_⟩
  intro z v p
  obtain ⟨x,y,u,d,e⟩ := a₁.2.2 z v p
  obtain ⟨t,w,g,f,h⟩ := a₀.2.2 x y u
  obtain ⟨_,_,_,c,_,i₀⟩ := l
  obtain ⟨_,_,_,c',_,i₁⟩ := m
  obtain ⟨_,_,_,c'',_,i₂⟩ := n
  have q₀ := i₀.1 _ _ g
  have q₁ := i₁.1 _ _ u
  have q₂ := i₂.1 _ _ p
  exact ⟨t,w,g,it.transitive _ _ _ ((c'' _).mp q₂.1).1 ((c' _).mp q₁.1).1
    ((c _).mp q₀.1).1 d f,it.transitive _ _ _ q₂.2.2.1 q₁.2.2.1 q₀.2.2.1 e h⟩

theorem adjacent (t : Trail V P L A J w f g h B) (i₀ : V.mem i V.omega) :
    Handoff V L (V.app f i) (V.app g i) (V.app h i)
      (V.app f (V.succ i)) (V.app g (V.succ i)) (V.app h (V.succ i)) := by
  obtain ⟨j,_,k,c,_⟩ := t.step _ i₀
  exact ⟨j,k,c⟩

theorem along (it : Iteration V P L T D₀) (t : Trail V P L A J w f g h B)
    (n₀ : V.mem n V.omega) (m₀ : V.mem m n) :
    Handoff V L (V.app f m) (V.app g m) (V.app h m) (V.app f n) (V.app g n) (V.app h n) := by
  let R := fun e : Nat → V.obj => ∀ i j b F k q U, V.mem i (e 0) → V.atPair (e 1) i j →
    V.atPair (e 2) i b → V.atPair (e 3) i F → V.atPair (e 1) (e 0) k → V.atPair (e 2) (e 0) q →
    V.atPair (e 3) (e 0) U → Handoff V (e 4) j b F k q U
  have z : V.D R := by unfold R Handoff Carries Bank13B2.Prefix; int16410
  have b := small n₀ _ m₀
  refine V.induct (push f (push g (push h (V.env L)))) R z
    (fun _ _ _ _ _ _ _ x => (V.laws.empty_spec _ x).elim) ?_ n n₀ m _ _ _ _ _ _ m₀
    (t.times.2 _ b).2 (t.rows.2 _ b).2 (t.labels.2 _ b).2
    (t.times.2 _ n₀).2 (t.rows.2 _ n₀).2 (t.labels.2 _ n₀).2
  intro a ma old i j b F k q U e x y r u v p
  change Handoff V L j b F k q U
  rw [←map_at t.times (x := i) x,←map_at t.rows (x := i) y,←map_at t.labels (x := i) r,
    ←map_at t.times (x := V.succ a) u,←map_at t.rows (x := V.succ a) v,
    ←map_at t.labels (x := V.succ a) p]
  rcases (V.mem_succ _ _).mp e with b'|rfl
  · have mi := small ma _ b'
    exact join_handoff it (t.tile _ mi) (t.tile _ ma) (t.tile _ (V.laws.infinity.1.2 _ ma))
      (old _ _ _ _ _ _ _ b' (t.times.2 _ mi).2 (t.rows.2 _ mi).2 (t.labels.2 _ mi).2
        (t.times.2 _ ma).2 (t.rows.2 _ ma).2 (t.labels.2 _ ma).2) (adjacent t ma)
  exact adjacent t ma

end IU13B2.Dyadic.InternalTree.Rise
