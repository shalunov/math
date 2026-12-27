import IU11121RowsGeometry
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem outside_size (cw : V.InfiniteCard w) (nw : V.Next w k)
    (sl : V.sub l k) (sm : V.AtMost l V.omega) :
    ∃ e, V.sub e k ∧ V.AtMost k e ∧ ∀ i, V.mem i e → ¬ V.mem i l := by
  have big : ¬ V.AtMost k w := smaller nw.1 nw.2.1
  have le := ZFCModel.trans sm (small_omega cw)
  obtain ⟨e,se,large,_,apart⟩ := whole_free_block cw big le sl le
  refine ⟨e,se,?_,fun i h => (apart i h).1⟩
  obtain ⟨o,ord,eq⟩ := V.laws.choice e
  rcases ord_compare (M := V) ord nw.1.1 with sub|m
  · exact ZFCModel.trans (sub_bound sub) (sym_bound eq)
  exact (large (ZFCModel.trans (small_of_equinum eq) (below_next nw cw m))).elim

theorem fresh_blocks (cw : V.InfiniteCard w) (nw : V.Next w k)
    (sl : V.sub l k) (sm : V.AtMost l V.omega) :
    ∃ B, (∀ i j m, V.atPair B i m → V.atPair B j m → i = j) ∧
      ∀ i, V.mem i k → ∃ J, Block V k l J ∧ ∀ m, V.mem m J → V.atPair B i m := by
  obtain ⟨e,se,ke,out⟩ := outside_size cw nw sl sm
  obtain ⟨p,pr⟩ := V.cartesian k V.omega
  have inf : V.InfiniteCard k := by
    refine ⟨nw.1,.inr ?_⟩
    rcases cw.2 with h|h
    · exact h ▸ nw.2.1
    exact nw.1.1.1 _ nw.2.1 _ h
  obtain ⟨f,mf,inj⟩ := ZFCModel.trans (prod_size inf pr (V.refl_bound _) (small_omega inf)) ke
  obtain ⟨B,hB⟩ := V.relate k e (push V.omega (V.env f))
    (fun z => ∃ n, V.mem n (z 2) ∧ V.atPair (z 3) (V.ordered (z 0) n) (z 1))
    (by apply D.some;apply D.both;apply D.atom;apply liftatPair;apply tIndex;apply tOrdered;all_goals apply tIndex)
  have read (i m) := rel_all hB i m
  refine ⟨B,?_,?_⟩
  · intro i j m h g
    obtain ⟨_,_,n,_,en⟩ := (read _ _).mp h
    obtain ⟨_,_,t,_,et⟩ := (read _ _).mp g
    exact (ordered_inj (M := V) (collide mf inj en et)).1
  intro i mi
  obtain ⟨J,hJ⟩ := V.cut e (push i (V.env B))
    (fun z => V.atPair (z 2) (z 1) (z 0)) (by sets16410)
  have sub : V.sub J e := fun _ h => ((hJ _).mp h).1
  refine ⟨J,⟨?_,fun _ h => se _ (sub _ h),fun _ h => out _ (sub _ h)⟩,
    fun _ h => ((hJ _).mp h).2⟩
  obtain ⟨T,hT⟩ := V.relate V.omega J (push i (V.env f))
    (fun z => V.atPair (z 3) (V.ordered (z 2) (z 0)) (z 1)) (by apply liftatPair;apply tIndex;apply tOrdered;all_goals apply tIndex)
  have bound : V.AtMost V.omega J := by
    apply disjoint_codes hT
    · intro n mn
      obtain ⟨me,edge⟩ := mf.2 _ ((prod_mem (V := V) pr).mpr ⟨mi,mn⟩)
      exact ⟨_,(hJ _).mpr ⟨me,(read i _).mpr ⟨mi,me,n,mn,edge⟩⟩,edge⟩
    intro a b m _ _ _ ha hb
    exact (ordered_inj (M := V) (collide mf inj ha hb)).2
  exact fun fin => infinite_omega V (finite_of_bound bound fin)

end
end IU11121.Spectra.FreshRows
