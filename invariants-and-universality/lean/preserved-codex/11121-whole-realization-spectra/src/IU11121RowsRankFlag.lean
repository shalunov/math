import IU11121RowsRankOrder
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


theorem rank_with_flag (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (sub : V.sub s x) (image : ∀ r, V.mem r s → V.mem (V.app l r) a)
    (box : ProdSet V.toSets a V.two t) : V.AtMost s t := by
  obtain ⟨_,ml⟩ := rank.1
  obtain ⟨T,hT⟩ := V.relate s t (push x (push l (push V.empty (V.env V.one))))
    (fun z => ∃ u v, z 1 = V.ordered u v ∧ V.atPair (z 3) (z 0) u ∧
      (v = z 5 ↔ LowerTie V (z 2) (z 3) (z 0))) (by
        repeat' first | apply dLexBit | apply D.atPair | apply D.orderedEq | apply D.some | apply D.both | apply D.iff | apply D.equal | apply D.atom)
  apply disjoint_codes hT
  · intro r mr
    by_cases tie : LowerTie V x l r
    · exact ⟨_,(prod_mem box).mpr ⟨image _ mr,(Forcing.two_iff V.laws _).mpr (.inr rfl)⟩,
        _,_,rfl,(ml.2 _ (sub _ mr)).2,iff_of_true rfl tie⟩
    exact ⟨_,(prod_mem box).mpr ⟨image _ mr,(Forcing.two_iff V.laws _).mpr (.inl rfl)⟩,
      _,_,rfl,(ml.2 _ (sub _ mr)).2,iff_of_false (Forcing.one_ne V.laws).symm tie⟩
  rintro r q _ mr mq _ ⟨u,v,rfl,hu,hv⟩ ⟨w,z,e,hw,hz⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact same_rank_flag P rank (sub _ mr) (sub _ mq) ((map_at ml hu).trans (map_at ml hw).symm)
    (hv.symm.trans hz)

theorem large_card (big : ¬ V.AtMost a V.omega) :
    ∃ k, V.InfiniteCard k ∧ V.AtMost a k ∧ V.AtMost k a := by
  obtain ⟨o,ord,eq⟩ := V.laws.choice a
  obtain ⟨k,ck,ok,_⟩ := initial ord
  have h := ZFCModel.trans (small_of_equinum eq) (small_of_equinum ok)
  refine ⟨k,⟨ck,.inr ?_⟩,h,ZFCModel.trans (sym_bound ok) (sym_bound eq)⟩
  rcases ord_compare (M := V) V.omega_ord ck.1 with m|m
  · exact (big (ZFCModel.trans h (sub_bound m))).elim
  exact m

end
end IU11121.Spectra.FreshRows
