import IU1772CoverageRanks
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

/-! Small ground subsets of an ordinal cannot contain an increasing
copy of n, even if that copy only appears in an outer universe. -/

theorem compose_injections (W : Space M) (hm : n ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (h : Below M n a) (k : Below M a b) : Below M n b := by
  obtain ⟨f,fm,hf⟩ := h
  obtain ⟨g,gm,hg⟩ := k
  let r := pairSep (fun i y => ∃ w ∈ a, pair i w ∈ f ∧ pair w y ∈ g) n b
  have v := (two fm gm).cons ha
  have m : r ∈ M := relation W hm hb v _ (Test.someIn W (parameter v 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up.up)))
  refine ⟨_,m,⟨rel_sub,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,hx,ex⟩ := hf.1.2 _ hi
    have xa := (pair_mem_prod.mp (hf.1.1 hx)).2
    obtain ⟨y,hy,ey⟩ := hg.1.2 _ xa
    refine ⟨y,rel_pair.mpr ⟨hi,(pair_mem_prod.mp (hg.1.1 hy)).2,_,xa,hx,hy⟩,?_⟩
    intro z hz
    obtain ⟨_,_,w,_,fw,gw⟩ := rel_pair.mp hz
    exact ey _ (ex _ fw ▸ gw)
  · intro i j y p q
    obtain ⟨_,_,s,_,fs,gs⟩ := rel_pair.mp p
    obtain ⟨_,_,w,_,fw,gw⟩ := rel_pair.mp q
    exact hf.2 _ _ _ fs (hg.2 _ _ _ gw gs ▸ fw)

theorem increasing_injection (W : Space M) (hn : n ∈ M) (ha : a ∈ M)
    (on' : OrdinalSet n) (ot : OrdinalSet t) (sub : a ⊆ t)
    (z : ZFSet.{u} → ZFSet.{u}) (za : ∀ i ∈ n, z i ∈ a)
    (inc : ∀ i ∈ n, ∀ j ∈ i, z j ∈ z i) : Below M n a := by
  obtain ⟨Y,hy⟩ := W.power (W.prod hn ha)
  let f := ranks n a Y
  have fm : f ∈ M := ranks_mem W hn ha hy.1
  have fs : f ⊆ prod n a := rel_sub
  have good : CorrectBefore a f n := ranks_correct on' ((hy.2 _).mpr ⟨fm,fs⟩)
  have bound (i) (hi : i ∈ n) : AboveEarlier a f i (z i) := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro j hj w hw e
      have jl := on'.1 _ hi _ hj
      have lt := inc i hi j hj
      rcases ot.2.2 _ (sub hw) _ (sub (za j jl)) with p|p|p
      · exact ot.2.1 _ (sub (za i hi)) _ lt _ p
      · rwa [p]
      exact (((good j jl w hw).mp e).2 _ p (za j jl) (ih j hj jl)).elim
  refine ⟨_,fm,⟨fs,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,⟨hy',⟨ya,up⟩,least⟩,_⟩ :=
      ot.least (d := fun y => y ∈ a ∧ AboveEarlier a f i y) ⟨z i,sub (za i hi),za i hi,bound i hi⟩
    refine ⟨y,(good _ hi _ ya).mpr ⟨up,fun w hw wa high => least w hw ⟨wa,high⟩⟩,?_⟩
    intro w ew
    have wa := (pair_mem_prod.mp (fs ew)).2
    have kw := (good _ hi _ wa).mp ew
    rcases ot.2.2 _ (sub wa) _ hy' with k|k|k
    · exact (least _ k ⟨wa,kw.1⟩).elim
    · exact k
    exact (kw.2 _ k ya up).elim
  · intro i j y ei ej
    obtain ⟨hi,ya⟩ := pair_mem_prod.mp (fs ei)
    have hj := (pair_mem_prod.mp (fs ej)).1
    rcases on'.2.2 _ hi _ hj with k|k|k
    · have r := ((good _ hj _ ya).mp ej).1 _ k _ ya ei
      exact (mem_asymm r r).elim
    · exact k
    have r := ((good _ hi _ ya).mp ei).1 _ k _ ya ej
    exact (mem_asymm r r).elim

theorem small_excludes_increasing (W : Space M) (hn : n ∈ M) (ha : a ∈ M)
    (init : Initial M n) (ot : OrdinalSet t) (sub : a ⊆ t) (sm : SmallIn M n a)
    (z : ZFSet.{u} → ZFSet.{u}) (za : ∀ i ∈ n, z i ∈ a)
    (inc : ∀ i ∈ n, ∀ j ∈ i, z j ∈ z i) : False := by
  obtain ⟨b,hb,_,k⟩ := sm
  exact init.2 _ hb (compose_injections W hn ha (W.down hn hb)
    (increasing_injection W hn ha init.1 ot sub z za inc) k)

end MixedBV.Ground.Relative.Native.Signed
end
