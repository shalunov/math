import TreeCommon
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
variable {forms : List Formula} (d₀ : Collapse V H A U g forms)
include d₀

theorem fixed_vector (r : V.mem m V.omega) (c : V.Map u m (C V)) (u₀ : V.mem u A) :
    V.app g u = u := by
  apply d₀.fixed u₀ (count_map c (sub_bound (small r)))
  intro z h l
  obtain ⟨_,n,rfl⟩ := c.1 _ h
  rw [d₀.ordered l,d₀.digit (small r _ n),d₀.real (c.2 _ n).1 (d₀.unpack l).2]

theorem fixed_node (v₀ : StemCode.ValidStems W S) (r : Node V V.omega (C V) S a f B₀ z)
    (m₀ : V.mem z A) : V.app g z = z := by
  obtain ⟨s,m,n,w,u,v,rfl,k⟩ := r
  obtain ⟨b,c⟩ := d₀.unpack m₀
  obtain ⟨e,h⟩ := d₀.unpack c
  obtain ⟨p,q⟩ := d₀.unpack h
  unfold Box
  rw [d₀.ordered m₀,d₀.ordered b,d₀.ordered c,d₀.ordered e,d₀.ordered h,
    d₀.stem_fixed ((v₀ _).mp k.stem).1 (d₀.unpack b).1,d₀.digit k.arity,
    d₀.digit k.level,d₀.digit k.width,fixed_vector d₀ k.arity k.inputs p,
    fixed_vector d₀ k.arity k.labels q]

theorem fixed_search (v : StemCode.ValidStems W S) (h : Search V S a f B₀ T E)
    (t : V.mem T A) (e : V.mem E A) : V.app g T = T ∧ V.app g E = E := by
  obtain ⟨_,_,r,b,c⟩ := search a f B₀ v
  obtain ⟨rfl,rfl⟩ := search_ext h r
  have l := fun i m p => fixed_node d₀ v ((h.nodes i).mp m) p
  refine ⟨d₀.fixed t b l,d₀.fixed e c ?_⟩
  intro z m w
  obtain ⟨_,_,x,y,rfl⟩ := h.links.1 _ m
  rw [d₀.ordered w,l _ x (d₀.unpack w).1,l _ y (d₀.unpack w).2]

theorem fixed_stem_bank (v : StemCode.ValidStems W S) (s₀ : V.mem S A) : V.app g S = S :=
  d₀.fixed s₀ (stems_count v) fun _ m u => d₀.stem_fixed ((v _).mp m).1 u

end IU13B2.Dyadic.InternalTree
