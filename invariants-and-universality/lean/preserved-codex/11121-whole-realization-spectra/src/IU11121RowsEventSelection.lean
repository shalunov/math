import IU11121RowsSliceValue
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def OnEvent (V : ZFCModel.{0}) (a r h : V.obj) :=
  ∀ x, V.mem x r → V.atPair a x (V.app h x)

def EventPart (V : ZFCModel.{0}) (i b μ y c f a r h o : V.obj) :=
  PartRaw V i b μ y c f h r o ∧ ∀ x z, V.mem x r → V.atPair h x z → V.atPair a x z

theorem dEventPart (V : ZFCModel.{0}) (i b μ y c f a r h o : ℕ) :
    V.D (fun s => EventPart V (s i) (s b) (s μ) (s y) (s c) (s f) (s a) (s r) (s h) (s o)) := by
  unfold EventPart
  apply D.both (dPartRaw V _ _ _ _ _ _ _ _ _)
  sets16410

theorem event_part_iff (pr : Probability V.toSets i b μ) (mf : V.Map f i y) (mr : V.mem r b) :
    EventPart V i b μ y c f a r h V.empty ↔ Part V i b μ y c f h r ∧ OnEvent V a r h := by
  unfold EventPart
  rw [part_iff pr mf]
  refine and_congr_right fun hh => ?_
  exact ⟨fun ev x mx => ev x _ mx (hh.1.1.2 _ (event_subset pr.1 mr _ mx)).2,
    fun ev x z mx p => map_at hh.1.1 p ▸ ev _ mx⟩

theorem event_parts_union (pr : Probability V.toSets i b μ) (mf : V.Map f i y)
    (mp : V.Map p V.omega b) (un : UnionSeq V.toSets p r)
    (ok : ∀ n, V.mem n V.omega → ∃ h, EventPart V i b μ y c f a (V.app p n) h V.empty) :
    ∃ h, EventPart V i b μ y c f a r h V.empty := by
  obtain ⟨w,pc,sub⟩ := disjointify pr.1 mp un
  obtain ⟨K,hK⟩ := V.cartesian i y
  obtain ⟨R,hR⟩ := V.relate V.omega (V.power K)
    (push p (push i (push b (push μ (push y (push c (push f (push a (V.env V.empty)))))))))
    (fun s => ∃ e, V.atPair (s 2) (s 0) e ∧
      EventPart V (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) e (s 1) (s 10))
    (by apply D.some;apply D.both (D.atPair V 6 1 0);exact dEventPart V 7 8 9 10 11 12 13 0 2 14)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro n mn
    obtain ⟨h,hh⟩ := ok _ mn
    refine ⟨h,(V.laws.power_spec _ _).mpr ?_,_,(mp.2 _ mn).2,hh⟩
    intro z m
    obtain ⟨x,mx,e⟩ := hh.1.1.1 _ m
    exact (hK _).mpr ⟨_,_,mx,(hh.1.1.2 _ mx).1,e⟩)
  have parts (n) (mn : V.mem n V.omega) :
      Part V i b μ y c f (V.app g n) (V.app p n) ∧ OnEvent V a (V.app p n) (V.app g n) := by
    obtain ⟨e,h,k⟩ := ev n mn
    apply (event_part_iff pr mf (mp.2 _ mn).1).mp
    rw [map_at mp (show V.atPair p n e from h)]
    exact k
  obtain ⟨h,mh,read⟩ := glue_map pr.1 pc mg (fun _ m => (parts _ m).1.1)
  refine ⟨h,(event_part_iff pr mf (pr.1.2.2.2 _ _ mp un)).mpr ⟨⟨mh,?_⟩,?_⟩⟩
  · intro e me er no
    apply null_pieces pr me pc.1 (fun x m => (pc.2.1 _).mp (er _ m))
    intro n t mn ct
    have mt := cap_event V.laws pr.1 me (pc.1.2 _ mn).1 ct
    refine (parts _ mn).1.2 _ mt (fun _ m => sub _ mn _ ((ct _).mp m).2) ?_
    intro x mx
    obtain ⟨xe,hit⟩ := (ct _).mp mx
    rw [← read _ _ mn hit]
    exact no _ xe
  · intro x mx
    obtain ⟨n,mn,hit⟩ := (pc.2.1 _).mp mx
    rw [read _ _ mn hit]
    exact (parts _ mn).2 _ (sub _ mn _ hit)

end
end IU11121.Spectra.FreshRows
