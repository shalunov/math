import TreeDecoder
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

theorem Window.reject (o : Window V U X) (ma : V.mem a U) (d : V.mem B₀ U)
    (e : V.mem s U) :
    Reject V V.omega X a B₀ s m n u v ↔ Reject V V.omega (C V) a B₀ s m n u v := by
  unfold Reject
  refine forall_congr' fun t => forall_congr' fun K => forall_congr' fun p =>
    forall_congr' fun r => forall_congr' fun g => ?_
  have z := o.basis.transitive
  have w := (components z (z _ d _ (g ▸ r : V.mem (V.ordered t K) B₀))).1
  simp only [o.compare e w ma,o.tests w e]

theorem Window.node (o : Window V U X) (ma : V.mem a U) (d : V.mem B₀ U)
    (valid : StemCode.ValidStems W S) :
    Node V V.omega X S a f B₀ z ↔ Node V V.omega (C V) S a f B₀ z := by
  have h := o.basis
  constructor
  · rintro ⟨s,m,n,w,u,v,rfl,r⟩
    exact ⟨_,_,_,_,_,_,rfl,r.stem,r.arity,r.level,r.width,r.longer,
      (o.map (h.vector r.arity r.width r.inputs r.padX)).mp r.inputs,
      (o.map (h.vector r.arity r.width r.labels r.padY)).mp r.labels,
      r.padX,r.padY,r.distinct,r.agrees,(o.reject ma d (h.stem valid r.stem)).mp r.reject⟩
  rintro ⟨s,m,n,w,u,v,rfl,r⟩
  exact ⟨_,_,_,_,_,_,rfl,r.stem,r.arity,r.level,r.width,r.longer,
    (o.map (h.vector r.arity r.width r.inputs r.padX)).mpr r.inputs,
    (o.map (h.vector r.arity r.width r.labels r.padY)).mpr r.labels,
    r.padX,r.padY,r.distinct,r.agrees,(o.reject ma d (h.stem valid r.stem)).mpr r.reject⟩

theorem rel_ext {P : V.obj → V.obj → Prop} (e : V.Rel X Y E P) (f : V.Rel X Y F P) :
    E = F := by
  have sub {a b : V.obj} (u : V.Rel X Y a P) (v : V.Rel X Y b P) : V.sub a b := by
    intro z h
    obtain ⟨_,_,x,y,rfl⟩ := u.1 _ h
    exact (v.2 _ _ x y).mpr ((u.2 _ _ x y).mp h)
  exact V.laws.ext _ _ fun _ => ⟨sub e f _,sub f e _⟩

theorem search_ext (h : Search V S a f B₀ T E) (k : Search V S a f B₀ Y F) :
    T = Y ∧ E = F := by
  obtain rfl := V.laws.ext _ _ fun z => (h.nodes z).trans (k.nodes z).symm
  exact ⟨rfl,rel_ext h.links k.links⟩

end IU13B2.Dyadic.InternalTree
