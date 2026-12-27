import IU11121RecursiveTruth
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem labels {left : Bool} (bi : Interval V.toSets i)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (mf : V.Map f s V.omega) (inj : V.InjOn f s) :
    ∃ A, V.sub A U ∧ Labels V i f A left ∧ Rays V i A := by
  obtain ⟨A,hA⟩ := V.relate V.omega Q (push f (V.env i))
    (fun z => ∃ a t, V.atPair (z 2) a (z 0) ∧ V.mem t (z 3) ∧
      V.mem (z 1) t ∧ Leaf V (z 3) a t left)
    (by cases left <;> unfold Leaf Lower <;>
        simp only [ite_true,Bool.false_eq_true,ite_false] <;> sets16410)
  have lab : Labels V i f A left := by
    intro n q
    refine (rel_all hA _ _).trans ⟨fun h => h.2.2,fun h => ?_⟩
    obtain ⟨a,t,e,ht,m,w⟩ := h
    obtain ⟨_,_,ins⟩ := bi
    obtain ⟨_,_,⟨hu,hv,_,eq⟩,_⟩ := (((ins _).mp ht).1.2.1 _ m).1
    exact ⟨(pair_domain mf e).2,(sq _).mpr ⟨_,_,hu,hv,eq⟩,a,t,e,ht,m,w⟩
  refine ⟨A,fun z m => (cube _).mpr (hA.1 z m),lab,?_⟩
  intro n _
  by_cases haveLeaf : ∃ a t, V.atPair f a n ∧ V.mem t i ∧ Leaf V i a t left
  · obtain ⟨a,t,e,ht,l⟩ := haveLeaf
    refine ⟨t,.inr ht,fun q => (lab _ _).trans ⟨?_,fun m => ⟨a,t,e,ht,m,l⟩⟩⟩
    rintro ⟨b,u,eb,hu,m,w⟩
    obtain rfl := same_node mf inj e eb
    exact (leaf_eq hu ht w l) ▸ m
  refine ⟨V.empty,.inl rfl,fun q => iff_of_false (fun h => ?_) (V.laws.empty_spec _)⟩
  obtain ⟨a,t,e,ht,_,l⟩ := (lab _ _).mp h
  exact haveLeaf ⟨a,t,e,ht,l⟩

theorem arrows (sq : ProdSet V.toSets V.omega V.omega Q)
    (pl : Plans V i p D r) (hull : Hull V D r V.omega a s)
    (mf : V.Map f s V.omega) (inj : V.InjOn f s) :
    ∃ C, V.sub C Q ∧ Arrows V r f C ∧ Ranked V C := by
  obtain ⟨C,hC⟩ := V.relate V.omega V.omega (push f (V.env r))
    (fun z => ∃ a k e, V.atPair (z 2) a (z 0) ∧ V.atPair (z 3) a k ∧
      V.mem e k ∧ V.atPair (z 2) e (z 1)) (by sets16410)
  have edges : Arrows V r f C := by
    intro n m
    refine (rel_all hC _ _).trans ⟨fun h => h.2.2,fun h => ?_⟩
    obtain ⟨x,k,y,e,l,v,m⟩ := h
    exact ⟨(pair_domain mf e).2,(pair_domain mf m).2,x,k,y,e,l,v,m⟩
  refine ⟨C,fun z m => (sq _).mpr (hC.1 z m),edges,?_⟩
  rintro H _ ⟨n,hn⟩
  obtain ⟨X,hX⟩ := V.cut s (push f (V.env H))
    (fun z => ∃ m, V.atPair (z 1) (z 0) m ∧ V.mem m (z 2)) (by sets16410)
  by_cases present : ∃ x, V.atPair f x n
  · obtain ⟨x,fx⟩ := present
    have xs := (pair_domain mf fx).1
    obtain ⟨u,k,_,h,uk,dis⟩ := pl.2.2.2.2 X
      ⟨x,hull.1 _ xs,(hX _).mpr ⟨xs,_,fx,hn⟩⟩
    obtain ⟨_,m,um,mh⟩ := (hX u).mp h
    refine ⟨m,mh,?_⟩
    intro l ml lh
    obtain ⟨v,j,e,vm,vj,ej,el⟩ := (edges _ _).mp ml
    obtain rfl := same_node mf inj um vm
    rw [pl.2.1 _ _ _ vj uk] at ej
    exact dis e ej ((hX _).mpr ⟨(pair_domain mf el).1,_,el,lh⟩)
  refine ⟨n,hn,?_⟩
  intro m e _
  obtain ⟨_,_,_,f',_⟩ := (edges _ _).mp e
  exact present ⟨_,f'⟩

end
end IU11121.Spectra.Recursive
