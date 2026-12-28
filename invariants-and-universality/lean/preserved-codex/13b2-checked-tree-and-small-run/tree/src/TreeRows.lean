import TreeAdvance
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

def At (V : ZFCModel.{0}) (b s m n w u v : V.obj) :=
  ∃ i z, V.atPair b i z ∧ z = Box V s m n w u v

theorem dAt (V : ZFCModel.{0}) (b s m n w u v : Nat) :
    V.D (fun e => At V (e b) (e s) (e m) (e n) (e w) (e u) (e v)) := by
  unfold At
  repeat first | apply dBox | apply D.atPair | apply D.both | apply D.some

theorem frame (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) : Frame V V.omega (C V) S a f B₀ s m n w u v := by
  obtain ⟨_,_,p,rfl⟩ := k
  exact (frame_mem h).mp (pair_domain g.1 p).2

theorem not_self (a : V.mem x x) : False := by
  have m : V.mem x (V.singleton x) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨i,n,d⟩ := V.laws.foundation _ (nonempty_set m)
  have eq : i = x := ((V.laws.pair_spec _ _ _).mp n).elim id id
  subst i
  exact d _ a m

theorem lower_level (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : V.mem i V.omega) (e : V.app b i = Box V s m n w u v) : V.sub i n := by
  let P := fun a : Nat → V.obj => ∀ z s m n w u v, V.atPair (a 1) (a 0) z →
    z = Box V s m n w u v → V.sub (a 0) n
  have p : V.D P := by
    unfold P
    repeat first | apply dBox | apply D.atPair | apply D.sub | apply D.every | apply D.imp
  refine V.induct (V.env b) P p ?_ ?_ _ k _ _ _ _ _ _ _ (g.1.2 _ k).2 e
  · exact fun _ _ _ _ _ _ _ _ _ _ t => (V.laws.empty_spec _ t).elim
  intro l d old z s m n w u v a e
  change V.atPair b (V.succ l) z at a
  obtain ⟨s',m',n',w',u',v',_,_,_,_,p',q,rfl,_⟩ := hop h g d
  have k := box_eq (q.symm.trans ((map_at g.1 a).trans e))
  have inc : V.sub l n' := old _ _ _ _ _ _ _ (g.1.2 _ d).2 p'
  change V.sub (V.succ l) n
  rw [← k.2.2.1]
  have nat : V.mem n' V.omega :=
    ((frame_mem h).mp (p' ▸ (g.1.2 _ d).1)).level
  rcases V.omega_ord.2.2 _ _ d nat with a|a|a
  · subst l
    exact refl _
  · exact down (join nat a) (fun _ t => (V.mem_succ _ _).mpr (.inl t))
  · exact (not_self (inc _ a)).elim

theorem unbounded (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (p : At V b s m n w u v) (k : V.mem i V.omega) :
    ∃ j r x y, At V b s m j r x y ∧ V.sub i j := by
  obtain ⟨l,_,a,rfl⟩ := p
  have t := (pair_domain g.1 a).1
  obtain ⟨d,c,b₁,b₂⟩ := larger t k
  have nat := V.laws.infinity.1.2 _ c
  have inc : V.mem l (V.succ d) := by
    rcases V.omega_ord.2.2 _ _ t c with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    exact (not_self (b₁ _ e)).elim
  obtain ⟨_,_,_,_,_,_,j,r,x,y,e,o,_⟩ := advance h g nat inc
  obtain ⟨rfl,rfl,_,_,_,_⟩ := box_eq ((map_at g.1 a).symm.trans e)
  exact ⟨j,r,x,y,⟨_,_,(g.1.2 _ nat).2,o⟩,
    down b₂ (down (fun _ a => (V.mem_succ _ _).mpr (.inl a)) (lower_level h g nat o))⟩

end IU13B2.Dyadic.InternalTree
