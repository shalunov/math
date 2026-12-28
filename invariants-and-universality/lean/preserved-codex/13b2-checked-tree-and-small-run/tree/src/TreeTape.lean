import TreeCoordinate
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

def ReadBitset (V : ZFCModel.{0}) (side : Bool) (o b s m i x : V.obj) :=
  ∀ j, V.mem j x ↔ V.mem j o ∧ Digit V side b s m i j

theorem dReadBitset (V : ZFCModel.{0}) (side : Bool) (o b s m i x : Nat) :
    V.D (fun e => ReadBitset V side (e o) (e b) (e s) (e m) (e i) (e x)) := by
  unfold ReadBitset
  repeat first | apply dDigit V side | apply D.iff | apply D.both | apply D.every | apply D.atom

theorem read_bitset (V : ZFCModel.{0}) (side : Bool) (b s m i : V.obj) :
    ∃ x, V.mem x (C V) ∧ ReadBitset V side V.omega b s m i x := by
  obtain ⟨x,d⟩ := V.cut V.omega (push b (push s (push m (V.env i))))
    (fun e => Digit V side (e 1) (e 2) (e 3) (e 4) (e 0)) (dDigit V side 1 2 3 4 0)
  exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ n => ((d _).mp n).1),d⟩

def Thread (V : ZFCModel.{0}) (side : Bool) (b s m f : V.obj) :=
  V.Map f m (C V) ∧ ∀ i, V.mem i m → ReadBitset V side V.omega b s m i (V.app f i)

theorem read_thread (V : ZFCModel.{0}) (side : Bool) (b s m : V.obj) :
    ∃ f, Thread V side b s m f := by
  obtain ⟨R,r⟩ := V.relate m (C V) (push V.omega (push b (push s (V.env m))))
    (fun e => ReadBitset V side (e 2) (e 3) (e 4) (e 5) (e 0) (e 1))
    (dReadBitset V side 5 6 7 8 0 1)
  exact select r (fun i _ => read_bitset V side b s m i)

theorem thread_exact {side : Bool} (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) (l : Thread V side b s m d) :
    Same V m w d (axis (V := V) side u v) := by
  intro i x y p r t j z
  have c : PairAt V side b s m i w y := ⟨_,_,_,k,t⟩
  rw [← map_at l.1 r,l.2 _ p]
  constructor
  · rintro ⟨_,w',x',a,e,u⟩
    exact (coherent h g side p a c e z).mp u
  exact fun e => ⟨small (frame h g k).width _ z,_,_,c,z,e⟩

theorem inputs_exact (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) (l : Thread V false b s m d) : Same V m w d u :=
  thread_exact h g k l

theorem labels_exact (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) (l : Thread V true b s m d) : Same V m w d v :=
  thread_exact h g k l

end IU13B2.Dyadic.InternalTree
