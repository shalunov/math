import TreeOperations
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

theorem finite_map (m₀ : V.mem m V.omega) (g : V.Map u m X) : FiniteSet V u := by
  obtain ⟨R,d⟩ := V.relate u m (V.env m)
    (fun z => ∃ y, z 0 = V.ordered (z 1) y) (by int16410)
  change V.Rel u m R (fun x y => ∃ z, x = V.ordered y z) at d
  apply finite_of_le (disjoint_codes d ?_ ?_) m₀
  · intro x n
    obtain ⟨_,k,l⟩ := g.1 _ n
    exact ⟨_,k,_,l⟩
  rintro _ _ i b c _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered i) ((map_at g (x := i) (y := y) b).symm.trans (map_at g c))

theorem old_container (h : Operations V U) (s₀ : V.mem S U) :
    ∃ Y, V.mem Y U ∧ ∀ z, Node V V.omega X S a f B₀ z → V.mem z Y := by
  have o := h.omega
  have r := V.refl_bound V.omega
  obtain ⟨D,d,e⟩ := h.finiteSets o r
  obtain ⟨P,p,q⟩ := h.product o d
  obtain ⟨A,b,c⟩ := h.finiteSets p (StemCode.count_product q r
    (StemCode.finite_subsets r (fun _ m => (e _).mp m)))
  have lists {m w u : V.obj} (i : V.mem m V.omega) (j : V.mem w V.omega)
      (g : V.Map u m X) (t : Pad V w u) : V.mem u A := by
    apply (c _).mpr
    refine ⟨?_,finite_map i g⟩
    intro x a
    obtain ⟨k,n,rfl⟩ := g.1 _ a
    have l := t _ _ a
    exact (q _).mpr ⟨_,_,small i _ n,(e _).mpr
      ⟨fun _ v => small j _ (l _ v),finite_of_le (sub_bound l) j⟩,rfl⟩
  obtain ⟨_,y,i⟩ := h.product s₀ o
  obtain ⟨_,z,j⟩ := h.product o o
  obtain ⟨_,u,k⟩ := h.product b b
  obtain ⟨_,v,l⟩ := h.product z u
  obtain ⟨_,w,m⟩ := h.product y v
  refine ⟨_,w,?_⟩
  rintro _ ⟨_,_,_,_,_,_,rfl,g⟩
  exact (m _).mpr ⟨_,_,(i _).mpr ⟨_,_,g.stem,g.arity,rfl⟩,
    (l _).mpr ⟨_,_,(j _).mpr ⟨_,_,g.level,g.width,rfl⟩,
      (k _).mpr ⟨_,_,lists g.arity g.width g.inputs g.padX,
        lists g.arity g.width g.labels g.padY,rfl⟩,rfl⟩,rfl⟩

structure Shared (V : ZFCModel.{0}) (U X S a f B₀ T E : V.obj) : Prop extends
    Search V S a f B₀ T E where
  states : V.mem T U
  edges : V.mem E U
  original : ∀ z, V.mem z T ↔ Node V V.omega X S a f B₀ z

theorem shared_search (h : Operations V U) (x : V.mem X U) (w : Portion V U (C V) X)
    (v : StemCode.ValidStems W S) (s₀ : V.mem S U) (ma : V.mem a U)
    (mf : V.mem f U) (d : V.mem B₀ U) : ∃ T E, Shared V U X S a f B₀ T E := by
  obtain ⟨_,b,c⟩ := old_container (X := X) (a := a) (f := f) (B₀ := B₀) h s₀
  obtain ⟨_,t,r⟩ := h.select b x s₀ ma mf d
  obtain ⟨_,e,l⟩ := h.edges t
  have g := fun z => (r z).trans (and_iff_right_of_imp (c z))
  have o : Window V U X := ⟨h.toBasis,w⟩
  exact ⟨_,_,⟨fun z => (g z).trans (o.node ma d v),l⟩,t,e,g⟩

end IU13B2.Dyadic.InternalTree
