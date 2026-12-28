import TreeView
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

open Fragment

/-- Two Separation instances, on omega, for columns of one graph. -/
def Columns (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ (side : Bool) b s m i, V.mem b U → V.mem s U → V.mem m U → V.mem i U →
    ∃ x, V.mem x U ∧ ReadBitset V side V.omega b s m i x

theorem columns (h : Universe V k χ H) (ω : V.mem V.omega H) : Columns V H := by
  intro side b s m i _ _ _ _
  obtain ⟨x,hx,g⟩ := read_bitset V side b s m i
  exact ⟨_,h.subset ω ((V.laws.power_spec _ _).mp hx),g⟩

theorem old_tape {side : Bool} (h : Basis V U) (c : Columns V U)
    (r : V.mem b U) (e : V.mem s U) (n : V.mem m V.omega)
    (t : Thread V side b s m f) : V.mem f U := by
  apply h.map (h.nat n) (finite_of_le (V.refl_bound _) n) t.1
  intro i d
  obtain ⟨x,y,u⟩ := c side _ _ _ _ r e (h.nat n) (h.nat (small n _ d))
  rwa [V.laws.ext (V.app f i) x (fun j => (t.2 _ d j).trans (u j).symm)]

theorem old_project (h : Basis V U) (x : V.mem p U) (y : V.mem q U)
    (a : V.mem m V.omega) (g : V.Map p m (C V)) (j : Projects V m p q J L)
    (l : V.Map L J (C V)) : V.mem J U ∧ V.mem L U := by
  have t := h.transitive
  have b : V.Map p m J :=
    ⟨g.1,fun i z => ⟨(j.1 _).mpr ⟨_,z,(g.2 _ z).2⟩,(g.2 _ z).2⟩⟩
  have onto : V.Onto p m J := by
    intro z hz
    obtain ⟨i,d,w⟩ := (j.1 _).mp hz
    exact ⟨i,d,map_at g w⟩
  have n := finite_of_le (size_of_range b onto) a
  have u : V.mem J U := by
    apply h.finite _ n
    intro z hz
    obtain ⟨_,_,w⟩ := (j.1 _).mp hz
    exact (components t (t _ x _ w)).2
  refine ⟨u,h.map u n l ?_⟩
  intro z hz
  obtain ⟨_,_,_,w⟩ := (j.2.2 _ _).mp (l.2 z hz).2
  exact (components t (t _ y _ w)).2

theorem decode (o : Window V U X) (c : Columns V U) (q₀ : Portion V U W.Q Q)
    (ma : V.mem a U) (d : V.mem B₀ U)
    (h : Search V S a f B₀ T E) (valid : StemCode.ValidStems W S)
    (sub : V.sub B₀ W.Q) (idx : Index V a f)
    (r : V.mem b U) (g : Branch V T E b) : Slice.FailureIn V U V.omega X Q a B₀ := by
  obtain ⟨s,m,_,_,_,_,z⟩ := initial h g
  have l := frame h g z
  obtain ⟨u,w⟩ := (valid _).mp l.stem
  have i := o.basis.stem valid l.stem
  obtain ⟨p,x⟩ := read_thread V false b s m
  obtain ⟨q,y⟩ := read_thread V true b s m
  obtain ⟨J,L,j⟩ := project x.1 y.1
  have k := from_panel (W := W) u w (limit_panel h g z x y valid sub idx) j
  obtain ⟨j',l'⟩ := old_project o.basis (old_tape o.basis c r i l.arity x)
    (old_tape o.basis c r i l.arity y) l.arity x.1 j k.2.1
  exact ⟨_,_,_,i,j',l',(o.defeat q₀ ma d i j' l').mpr k⟩

end IU13B2.Dyadic.InternalTree
