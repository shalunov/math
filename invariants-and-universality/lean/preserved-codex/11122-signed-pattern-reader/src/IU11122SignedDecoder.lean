import IU11122SignedName

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {U H J I S Z W Lc out : V.obj}

/-- The composite stream decoder is itself a map in the same model.
The fallback describes all failed streams, including streams other
than those emitted by the chosen name. -/
def Undo (V : ZFCModel.{0}) (J I a Lc S f g out : V.obj) :=
  SignedMaps V S I f g ∧ V.Map out J S ∧
  (∀ W, V.mem W J → V.app out W = V.app g (V.app Lc W)) ∧
  (∀ W, V.mem W J → (¬ ∃ y, Normalized V y ∧ CutLimit V W y) →
    V.app Lc W = a ∧ V.app out W = V.app g a ∧ ZeroCut V (V.app out W))

theorem make_undo (dc : Decoder V b J I a Lc) :
    ∃ S f g out, Undo V J I a Lc S f g out := by
  obtain ⟨S,f,g,iso⟩ := signed_maps dc.interval
  obtain ⟨R,hR⟩ := V.relate J S (push Lc (V.env g)) (fun z =>
      ∃ y, V.atPair (z 2) (z 0) y ∧ V.atPair (z 3) y (z 1)) (by int16410)
  obtain ⟨out,mout,sel⟩ := select hR (by
    intro W m
    obtain ⟨i,h⟩ := dc.map.2 W m
    obtain ⟨s,k⟩ := iso.inverse.2 _ i
    exact ⟨_,s,_,h,k⟩)
  have comp (W) (m : V.mem W J) : V.app out W = V.app g (V.app Lc W) := by
    obtain ⟨y,h,k⟩ := sel _ m
    have eq : V.app Lc W = y := map_at dc.map h
    rw [eq]
    exact (map_at iso.inverse k).symm
  refine ⟨S,f,g,out,iso,mout,comp,?_⟩
  intro W m no
  obtain ⟨e,d,_,z⟩ := signed_fallback dc iso m no
  rw [comp W m]
  exact ⟨e,d,z⟩

theorem undo_reads (dc : Decoder V b J I a Lc) (un : Undo V J I a Lc S f g out)
    (cx : SignedCut V x) (ph : Phi V x y) (m : V.mem W J) (lim : CutLimit V W y) :
    V.app f x = y ∧ V.app Lc W = y ∧ V.app g (V.app Lc W) = x ∧ V.app out W = x := by
  have iso := un.1
  have eq := phi_unique (iso.normalize _ ((iso.signed _).mpr cx)) ph
  have read := dc.reads W m y (phi_normalized cx ph) lim
  have id : V.app g (V.app Lc W) = x := by
    rw [read,← eq]
    exact iso.left cx
  exact ⟨eq,read,id,(un.2.2.1 _ m).trans id⟩

/-- In particular a rational negative endpoint is excluded. Testing only
nonmembership in the magnitude would include that endpoint. -/
theorem negative_boundary (cx : SignedCut V x) (mag : NegativePart V x y)
    (ha : 0 < A) (hb : 0 < B) (exactWeight : Weight A B y) :
    ¬ V.mem (frac A B) y ∧ ¬ V.mem (minusQ A B) x := by
  refine ⟨fun m => rat_irrefl (positive ha hb) ((exactWeight _).mp m).2,?_⟩
  intro m
  obtain ⟨q,pq,l,n⟩ := (negative_strict cx mag (positive ha hb)).mp m
  exact n ((exactWeight q).mpr ⟨pq,l⟩)

end
end IU11122
