import TreeLocalMax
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

theorem predense (n : V.mem N A) (r : ReadsTable V (V.app f W.Q) (V.app f N) F B)
    (w : Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) L)
    (m : Maximal V (V.app f W.Q) L B)
    {G : Set V.obj} (z : Generic (first V) G) (v : V.sUnion F ∈ G) :
    ∀ x, (successor W z).valid x →
      ∃ y, (Ext z).mem y ((emb z).j B) ∧ Cross.Bound (successor W z) x y := by
  obtain ⟨_,_,_,d,_,a,j,_,u⟩ := h.determined n r w m
  exact Cross.coverage z ((h.master.trace z v _ (h.master.filter.sub _ j)).mpr j) d u
end ChosenHull

theorem chosen (d : Prepared W H A U f forms) (m : V.mem p A) (v : Valid V p) :
    ∃ F g R w, ChosenHull W H A U f p F g forms ∧ Reads V A U f F R w := by
  obtain ⟨_,_,t,h⟩ := d.candidate.slice.master m v
  obtain ⟨_,_,s⟩ := d.candidate.slice.reads h
  exact ⟨_,_,_,_,⟨d,t,h⟩,s⟩

end IU13B2.Dyadic.InternalTree
