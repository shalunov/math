import TreeForward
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

def Forward (V : ZFCModel.{0}) (x y : V.obj) :=
  ∃ s m n w u v l r p q, x = Box V s m n w u v ∧ y = Box V s m l r p q ∧
    V.sub n l ∧ V.sub w r ∧ Same V m w u p ∧ Same V m w v q

theorem dForward (V : ZFCModel.{0}) (x y : Nat) :
    V.D (fun e => Forward V (e x) (e y)) := by
  unfold Forward
  repeat first | apply dBox | apply dSame | apply D.sub | apply D.some | apply D.both

theorem Step.forward (e : Step V x y) : Forward V x y := by
  obtain ⟨s,m,n,w,u,v,_,r,p,q,rfl,rfl,rfl,h⟩ := e
  exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,fun _ a => (V.mem_succ _ _).mpr (.inl a),h⟩

theorem same_join (h : Same V m w u x) (k : Same V m r x y)
    (g : V.Map x m (C V)) (s : V.sub w r) : Same V m w u y :=
  fun i _ _ a b c => chain (h _ _ _ a b (g.2 i a).2) (shrink (k _ _ _ a (g.2 i a).2 c) s)

theorem connect (b : Search V S a f B₀ T E) (n : V.mem y T)
    (h : Forward V x y) (k : Forward V y z) : Forward V x z := by
  obtain ⟨s,m,i,w,u,v,l,r,p,q,rfl,rfl,t,c,d,e⟩ := h
  obtain ⟨_,_,_,_,_,_,j,g,X,Y,h,rfl,t',c',d',e'⟩ := k
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := box_eq h
  have m₀ := (frame_mem b).mp n
  exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,down t t',down c c',
    same_join d d' m₀.inputs c,same_join e e' m₀.labels c⟩

theorem hop (h : Search V S a f B₀ T E) (k : Branch V T E b) (m : V.mem i V.omega) :
    Step V (V.app b i) (V.app b (V.succ i)) :=
  (h.links.2 _ _ (k.1.2 _ m).1 (k.1.2 _ (V.laws.infinity.1.2 _ m)).1).mp (k.2 i m)

theorem advance (h : Search V S a f B₀ T E) (k : Branch V T E b)
    (m : V.mem i V.omega) (n : V.mem j i) : Forward V (V.app b j) (V.app b i) := by
  let P := fun e : Nat → V.obj => ∀ j x y, V.mem j (e 0) → V.atPair (e 1) j x →
    V.atPair (e 1) (e 0) y → Forward V x y
  have p : V.D P := by
    unfold P
    repeat first | apply dForward | apply D.atPair | apply D.every | apply D.imp | apply D.atom
  refine V.induct (V.env b) P p (fun _ _ _ t => (V.laws.empty_spec _ t).elim) ?_
    i m j _ _ n (k.1.2 _ (small m _ n)).2 (k.1.2 _ m).2
  intro l a old j x y w s t
  change V.atPair b j x at s
  change V.atPair b (V.succ l) y at t
  have g := (hop h k a).forward
  rw [map_at k.1 t] at g
  rcases (V.mem_succ _ _).mp w with u|u
  · exact connect h (k.1.2 _ a).1 (old j _ _ u s (k.1.2 _ a).2) g
  subst j
  rwa [map_at k.1 s] at g

end IU13B2.Dyadic.InternalTree
