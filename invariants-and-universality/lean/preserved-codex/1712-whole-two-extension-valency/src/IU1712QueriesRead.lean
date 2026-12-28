import IU1712GraphQueries
/-! Graph queries in the very same extension. These are the original graphs,
arbitrary set-coded host families, and actual embedding witnesses. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion
variable {M N L t I F X D w y : ZFSet.{u}} {k : Kind}

theorem produce_win (W : Space N) (h : Minimum N k L t) : ∃ w ∈ N, Win N k L t w := by
  obtain ⟨I,im,F,fm,e,c⟩ := h.1
  exact ⟨_,W.pairing im fm,split_iff.mpr ⟨im,fm,e,c⟩⟩

theorem produce_miss (W : Space N) (h : Minimum N k L t)
    (im : I ∈ N) (fm : F ∈ N) (fam : Hosts N k L I F) (small : ¬ Below N t I) :
    ∃ x ∈ N, Miss N k L (pair I F) x := by
  by_contra! none
  apply small
  refine h.2 _ im _ fm ⟨fam,?_⟩
  intro X xm D dm guest
  by_contra no
  exact none _ (W.pairing xm dm) (split_iff.mpr ⟨im,fm,split_iff.mpr ⟨xm,dm,guest,no⟩⟩)

theorem produce_map (W : Space N) (win : Win N k L t w)
    (xm : X ∈ N) (dm : D ∈ N) (guest : Guest N k L X D) :
    ∃ y ∈ N, Response N k (pair w (pair X D)) y := by
  obtain ⟨I,im,F,fm,rfl,_,c⟩ := win
  obtain ⟨i,ii,Y,ym,H,hm,E,em,at',e⟩ := c.2 _ xm _ dm guest
  have m := W.down im ii
  have a := W.pairing hm em
  have b := W.pairing ym a
  have y := W.pairing m b
  exact ⟨_,y,split_iff.mpr ⟨W.pairing im fm,W.pairing xm dm,
    split_iff.mpr ⟨im,fm,split_iff.mpr ⟨xm,dm,
    split_iff.mpr ⟨m,b,ii,split_iff.mpr ⟨ym,a,split_iff.mpr ⟨hm,em,at',e⟩⟩⟩⟩⟩⟩⟩

theorem response_map (h : Response N k (pair (pair I F) (pair X D)) y) :
    ∃ i ∈ I, ∃ Y ∈ N, ∃ H ∈ N, ∃ E ∈ N, y = pair i (pair Y (pair H E)) ∧
      Relative.At N F i Y H ∧ Relative.Embedding N k X D Y H E := by
  obtain ⟨_,_,h⟩ := split_iff.mp h
  obtain ⟨_,_,h⟩ := split_iff.mp h
  obtain ⟨_,_,h⟩ := split_iff.mp h
  obtain ⟨i,_,b,_,rfl,m,Y,ym,c,_,rfl,H,hm,E,em,rfl,a,e⟩ := h
  exact ⟨_,m,_,ym,_,hm,_,em,rfl,a,e⟩

end IU1712.Pairing
end
