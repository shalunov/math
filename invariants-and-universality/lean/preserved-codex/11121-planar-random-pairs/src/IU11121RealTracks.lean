import IU11121BinaryLeb
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

variable {F' U : W.obj}
def Outcome {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (F' : W.obj) (l v : V.obj) (i r T : W.obj) :=
  W.Map T (R.old k) i ∧ W.InjOn T (R.old k) ∧ ∃ U, Track R F' U l v ∧
    ∀ z, W.mem z (R.old k) → W.app T z = W.app r (W.app U z)

theorem realize_track {r' i' : W.obj} (track : Track R F' U l v)
    (into : ∀ t, Recurrent W t → W.mem (W.app r' t) i')
    (inj : ∀ a d, Recurrent W a → Recurrent W d → W.app r' a = W.app r' d → a = d)
    (mr : ∃ x y, Space W W.omega x ∧ W.Map r' x y) :
    ∃ T, Outcome R F' l v i' r' T := by
  obtain ⟨_,_,sp,m⟩ := mr
  obtain ⟨_,_,mu⟩ := track.1
  obtain ⟨A,hA⟩ := W.relate (R.old k) i' (push U (W.env r'))
    (fun z => ∃ t, W.atPair (z 2) (z 0) t ∧ W.atPair (z 3) t (z 1)) (by sets16410)
  obtain ⟨T,mt,q⟩ := select hA (fun z hz =>
    ⟨_,into _ (track.2.2.1 _ hz),_,(mu.2 _ hz).2,(m.2 _ ((sp _).mpr (track.2.2.1 _ hz).1)).2⟩)
  have ev (z) (hz : W.mem z (R.old k)) : W.app T z = W.app r' (W.app U z) := by
    obtain ⟨t,e,f⟩ := q z hz
    change W.atPair U z t at e
    rw [map_at mu e]
    exact (map_at m f).symm
  refine ⟨T,mt,?_,U,track,ev⟩
  intro a d ha hd eq
  rw [ev a ha,ev d hd] at eq
  exact track.2.1 _ _ ha hd (inj _ _ (track.2.2.1 _ ha) (track.2.2.1 _ hd) eq)

def RealPair {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (F' : W.obj) (l : V.obj) (I B μ X Y : W.obj) :=
  Leb W.toSets I B μ ∧
    ∃ x b c f g r, Data W W.omega x b c f g ∧ Ranks W x b g r ∧
      OpenUnit W (W.app g x) I ∧ Distribution W x b g r I B μ ∧
      Outcome R F' l V.empty I r X ∧ Outcome R F' l V.one I r Y

include G in
theorem realize_both (arr : ArrayBit R F') (pr : ProdSet V.toSets V.two V.omega i)
    (mf : V.Map l i V.omega) (il : V.InjOn l i) :
    ∃ I B μ X Y, RealPair R F' l I B μ X Y := by
  obtain ⟨x,b,c,f,g,r,I,B,μ,P,rank,unit,lb,ds,into,inj⟩ := binary_lebesgue W
  obtain ⟨u,tu⟩ := split_track R G arr pr mf il ((Forcing.two_iff V.laws _).mpr (.inl rfl))
  obtain ⟨v,tv⟩ := split_track R G arr pr mf il ((Forcing.two_iff V.laws _).mpr (.inr rfl))
  obtain ⟨_,mr⟩ := rank.1
  obtain ⟨X,hx⟩ := realize_track R tu into inj ⟨_,_,P.alg.1,mr⟩
  obtain ⟨Y,hy⟩ := realize_track R tv into inj ⟨_,_,P.alg.1,mr⟩
  exact ⟨I,B,μ,X,Y,lb,x,b,c,f,g,r,P,rank,unit,ds,hx,hy⟩

end
end IU11121.ProductSpace
