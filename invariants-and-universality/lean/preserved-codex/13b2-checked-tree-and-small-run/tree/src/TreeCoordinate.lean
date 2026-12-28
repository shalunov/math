import TreeRows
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

def axis (side : Bool) (u v : V.obj) : V.obj := if side then v else u

theorem axis_row (side : Bool) (e : Frame V V.omega (C V) S a f B₀ s m n w u v) :
    V.Map (axis (V := V) side u v) m (C V) ∧ Pad V w (axis (V := V) side u v) := by
  cases side
  · exact ⟨e.inputs,e.padX⟩
  exact ⟨e.labels,e.padY⟩

theorem axis_advance (side : Bool)
    (h : Forward V (Box V s m n w u v) (Box V s m l r p q)) :
    V.sub w r ∧ Same V m w (axis (V := V) side u v) (axis (V := V) side p q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,_,t,k,z⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := box_eq a
  obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := box_eq b
  cases side
  · exact ⟨t,k⟩
  exact ⟨t,z⟩

def PairAt (V : ZFCModel.{0}) (side : Bool) (b s m i w x : V.obj) :=
  ∃ n u v, At V b s m n w u v ∧ V.atPair (axis (V := V) side u v) i x

theorem dPairAt (V : ZFCModel.{0}) (side : Bool) (b s m i w x : Nat) :
    V.D (fun e => PairAt V side (e b) (e s) (e m) (e i) (e w) (e x)) := by
  cases side <;> simp only [PairAt,axis,Bool.false_eq_true,↓reduceIte] <;>
    repeat first | apply dAt | apply D.atPair | apply D.both | apply D.some

theorem coherent (h : Search V S a f B₀ T E) (g : Branch V T E b) (side : Bool)
    (j : V.mem i m) (p : PairAt V side b s m i w x) (q : PairAt V side b s m i r y)
    (a₁ : V.mem z w) (a₂ : V.mem z r) : V.mem z x ↔ V.mem z y := by
  obtain ⟨n,u,v,⟨k,_,c,rfl⟩,p⟩ := p
  obtain ⟨l,t,d,⟨o,_,e,rfl⟩,q⟩ := q
  have ci := pair_domain g.1 c
  have ei := pair_domain g.1 e
  have ce := map_at g.1 c
  have ee := map_at g.1 e
  rcases V.omega_ord.2.2 _ _ ci.1 ei.1 with s'|s'|s'
  · subst o
    obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := box_eq (ce.symm.trans ee)
    have k := (axis_row side ((frame_mem h).mp ci.2)).1
    rw [(map_at k p).symm.trans (map_at k q)]
  · have fwd := advance h g ei.1 s'
    rw [ce,ee] at fwd
    exact (axis_advance side fwd).2 _ _ _ j p q _ a₁
  have fwd := advance h g ci.1 s'
  rw [ce,ee] at fwd
  exact ((axis_advance side fwd).2 _ _ _ j q p _ a₂).symm

def Digit (V : ZFCModel.{0}) (side : Bool) (b s m i z : V.obj) :=
  ∃ w x, PairAt V side b s m i w x ∧ V.mem z w ∧ V.mem z x

theorem dDigit (V : ZFCModel.{0}) (side : Bool) (b s m i z : Nat) :
    V.D (fun e => Digit V side (e b) (e s) (e m) (e i) (e z)) := by
  unfold Digit
  repeat first | apply dPairAt V side | apply D.both | apply D.some | apply D.atom

end IU13B2.Dyadic.InternalTree
