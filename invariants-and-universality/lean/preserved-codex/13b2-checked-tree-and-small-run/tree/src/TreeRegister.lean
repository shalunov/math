import TreeCollapsed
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

open Fragment FirstTrace IU11121.Forcing
variable {forms : List Formula}
namespace ChosenHull
variable (h : ChosenHull W H A U f p F g forms)
include h

theorem registered (n : V.mem N A) :
    ∃ a D u, V.mem a F ∧ V.mem D A ∧ V.mem u (V.app f W.Q) ∧
      Seal V V.omega (C V) (pres V).carrier W.Q N a D u := by
  have c := h.ready.candidate
  obtain ⟨Y,y,z⟩ := h.ready.acquires.1 _ n
  obtain ⟨i,m,l⟩ := c.slice.meets h.schedule y (depot_dense (W := W) z)
  have a := row_in_filter h.master.master.desc h.master.rows h.master.generates i m
  have u := (c.slice.entry.mp (h.master.filter.sub _ a)).1
  obtain ⟨D,v,e,r,j⟩ := h.ready.acquires.2 _ _ n u (((z _).mp l).2)
  obtain ⟨d,k⟩ := c.slice.d.unpack e
  exact ⟨_,_,_,a,d,(c.slice.d.stock W c.second).mpr ⟨r,k⟩,j⟩

theorem readback (n : V.mem N A) (r : ReadsTable V (V.app f W.Q) (V.app f N) F B)
    (j : Single V B) (k : V.mem a F) (m : V.mem D₀ A)
    (d : Sample V (pres V).carrier W.Q N a D₀) : D₀ = B := by
  have c := h.ready.candidate
  have z := c.slice.d
  obtain ⟨_,v⟩ := StemCode.valid_stems_exist W
  have small := count_single v d.1 d.2.1
  have e := (c.slice.entry.mp (h.master.filter.sub _ k)).1
  have sub : V.sub D₀ B := by
    intro q b
    have y := z.hull.elements _ m small _ b
    obtain ⟨t,w,x,l,u⟩ := h.ready.supports _ _ _ n (z.hull.pairs _ _ e y) (d.2.2.1 _ b)
    exact (h.lookup n r (d.1 _ b) y).mpr
      ⟨t,h.master.filter.weaker _ _ k (c.slice.entry.mpr ⟨w,((pres V).valid _).mp x⟩) u,l⟩
  apply V.laws.ext
  intro q
  refine ⟨sub _,?_⟩
  intro b
  obtain ⟨x,y⟩ := (z.stock W c.second).mp (((r _).mp b).1)
  obtain ⟨t,i,o⟩ := (h.lookup n r x y).mp b
  obtain ⟨s,K,_,eq⟩ := split_stock W x
  have u : StemAt V s q := ⟨K,eq⟩
  obtain ⟨q',b',w⟩ := d.2.2.2 _ _ _ x u
    (c.slice.sub _ (h.master.filter.sub _ i)) o (fun clash =>
      clash.blocks h.master.master.valid (h.master.extendsFilter _ k).2.2
        (h.master.extendsFilter _ i).2.2)
  exact (j _ _ _ (sub _ b') b w u) ▸ b'
end ChosenHull

end IU13B2.Dyadic.InternalTree
