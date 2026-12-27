import IU1772CoverageOrderType
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Allocate a second interval for any two short supports.
All graphs and initial segments are sets of M. -/

theorem ranks_unique (ot : OrdinalSet t) (sub : a ⊆ t) (good : CorrectBefore a f n)
    (subs : f ⊆ prod n a) (p : pair i x ∈ f) (q : pair i y ∈ f) : x = y := by
  obtain ⟨hi,xa⟩ := pair_mem_prod.mp (subs p)
  have ya := (pair_mem_prod.mp (subs q)).2
  have hx := (good _ hi _ xa).mp p
  have hy := (good _ hi _ ya).mp q
  rcases ot.2.2 _ (sub xa) _ (sub ya) with l|l|l
  · exact (hy.2 _ l xa hx.1).elim
  · exact l
  exact (hx.2 _ l ya hy.1).elim

theorem ranks_injective (on' : OrdinalSet n) (good : CorrectBefore a f n)
    (subs : f ⊆ prod n a) (p : pair i x ∈ f) (q : pair j x ∈ f) : i = j := by
  obtain ⟨hi,xa⟩ := pair_mem_prod.mp (subs p)
  have hj := (pair_mem_prod.mp (subs q)).1
  rcases on'.2.2 _ hi _ hj with l|l|l
  · have r := ((good _ hj _ xa).mp q).1 _ l _ xa p
    exact (mem_asymm r r).elim
  · exact l
  have r := ((good _ hi _ xa).mp p).1 _ l _ xa q
  exact (mem_asymm r r).elim

theorem shift_total (W : Space M) (hn : n ∈ M) (reg : Regular M n) (hk : k ∈ n)
    (fm : f ∈ M) (fs : f ⊆ prod n (n \ k)) (good : CorrectBefore (n \ k) f n) :
    ∀ i ∈ n, ∃ y, pair i y ∈ f := by
  have sub : n \ k ⊆ n := fun _ e => (mem_sdiff.mp e).1
  have o := reg.1.1
  intro i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro hi
    have ex : ∃ y ∈ n, y ∈ n \ k ∧ AboveEarlier (n \ k) f i y := by
      by_contra bad
      apply reg.2.2.2 _ hi
      refine ⟨part i n f,inter_mem W fm (W.prod (W.down hn hi) hn),
        ⟨fun _ e => (mem_inter.mp e).2,?_⟩,?_⟩
      · intro j hj
        obtain ⟨w,fw⟩ := ih j hj (o.1 i hi j hj)
        exact ⟨_,part_pair.mpr ⟨fw,hj,sub (pair_mem_prod.mp (fs fw)).2⟩,
          fun _ e => ranks_unique o sub good fs (part_pair.mp e).1 fw⟩
      · intro y hy
        have high : ∃ v ∈ n, v ∈ n \ k ∧ (y = v ∨ y ∈ v) := by
          by_cases l : y ∈ k
          · exact ⟨k,hk,mem_sdiff.mpr ⟨hk,fun e => mem_asymm e e⟩,.inr l⟩
          exact ⟨y,hy,mem_sdiff.mpr ⟨hy,l⟩,.inl rfl⟩
        obtain ⟨v,hv,ev,l⟩ := high
        have no : ¬ AboveEarlier (n \ k) f i v := fun r => bad ⟨v,hv,ev,r⟩
        unfold AboveEarlier at no
        push Not at no
        obtain ⟨j,hj,w,hw,fw,ne⟩ := no
        have wn := sub hw
        refine ⟨j,hj,w,wn,part_pair.mpr ⟨fw,hj,wn⟩,?_⟩
        rcases o.2.2 w wn v hv with lt|eq|gt
        · exact (ne lt).elim
        · rwa [eq]
        rcases l with rfl|l
        · exact .inr gt
        exact .inr (o.2.1 _ wn _ gt _ l)
    obtain ⟨y,⟨_,⟨ya,up⟩,least⟩,_⟩ := o.least ex
    exact ⟨_,(good i hi y ya).mpr ⟨up,fun w hw wa high => least w hw ⟨wa,high⟩⟩⟩

theorem shift_interval (W : Space M) (hn : n ∈ M) (reg : Regular M n) (hk : k ∈ n) (hl : j ∈ n) :
    ∃ c ∈ n, k ⊆ c ∧ Below M j (c \ k) := by
  have o := reg.1.1
  have m := diff_mem W hn (W.down hn hk)
  obtain ⟨Y,hy⟩ := W.power (W.prod hn m)
  let f := ranks n (n \ k) Y
  have fm : f ∈ M := ranks_mem W hn m hy.1
  have fs : f ⊆ prod n (n \ k) := rel_sub
  have good : CorrectBefore (n \ k) f n := ranks_correct o ((hy.2 _).mpr ⟨fm,fs⟩)
  have total := shift_total W hn reg hk fm fs good
  obtain ⟨c,fc⟩ := total j hl
  have ck := (pair_mem_prod.mp (fs fc)).2
  obtain ⟨cn,out⟩ := mem_sdiff.mp ck
  have sub : k ⊆ c := by
    rcases o.2.2 c cn k hk with e|e|e
    · exact (out e).elim
    · exact e ▸ fun _ h => h
    exact fun _ h => o.2.1 c cn k e _ h
  have cm := diff_mem W (W.down hn cn) (W.down hn hk)
  refine ⟨c,cn,sub,_,inter_mem W fm (W.prod (W.down hn hl) cm),
    ⟨fun _ e => (mem_inter.mp e).2,?_⟩,
    fun _ _ _ p q => ranks_injective o good fs (mem_inter.mp p).1 (mem_inter.mp q).1⟩
  intro i hi
  obtain ⟨w,fw⟩ := total i (o.1 j hl i hi)
  have wt := (pair_mem_prod.mp (fs fw)).2
  have wc := ((good j hl c ck).mp fc).1 _ hi _ wt fw
  exact ⟨_,part_pair.mpr ⟨fw,hi,mem_sdiff.mpr ⟨wc,(mem_sdiff.mp wt).2⟩⟩,
    fun _ e => ranks_unique o (fun _ u => (mem_sdiff.mp u).1) good fs (mem_inter.mp e).1 fw⟩

end MixedBV.Ground.Relative.Native.Signed
end
