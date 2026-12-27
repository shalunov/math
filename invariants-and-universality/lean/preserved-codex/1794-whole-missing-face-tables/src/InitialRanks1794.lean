import TraceCount1794

/-! Rank the first representatives in the same initial ordinal. Neither direction can leave a proper initial segment. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem Ground.initial_ranks (d : Ground V) (hk : K ∈ V) (o : OrdinalDomain K)
    (init : SetInitial V K) (hy : Y ∈ V) (sub : Y ⊆ K) (le : SetAtMost V K Y) :
    ∃ F ∈ V, SingleOn Y K F ∧ (∀ x ∈ Y, ∃ i ∈ K, pairSet x i ∈ F) ∧
      (∀ i ∈ K, ∃ x ∈ Y, pairSet x i ∈ F) ∧
      ∀ i ∈ K, ∀ x ∈ Y, ∀ y ∈ Y, pairSet x i ∈ F → pairSet y i ∈ F → x.Equiv y := by
  obtain ⟨L,hl,u,v⟩ := d.ordinal_order hk o
  obtain ⟨_,_,pool⟩ := d.rank_pool hk hk
  obtain ⟨F,r⟩ := pool.maximal d hk hy sub hl
  have l := v.restrict sub
  have one := r.matching.single l o
  have inv {i x y : Obj.{u}} (hi : i ∈ K) (hx : x ∈ Y) (hy : y ∈ Y) := r.matching.inverse l o hi hx hy
  have hf := r.inside
  have inc := PSet.subset_iff.mp sub
  have onto : ∀ i ∈ K, ∃ x ∈ Y, pairSet x i ∈ F := by
    by_contra miss
    have all := (r.compare l o).resolve_right miss
    obtain ⟨i,t⟩ := not_forall.mp miss
    obtain ⟨hi,m⟩ := Classical.not_imp.mp t
    have iv := d.trans hk hi
    apply init _ hi
    refine d.compose hk hy iv le ?_
    apply d.map_bound iv hy (fun j y => pairSet y j ∈ F)
    · unfold Binary; ground_formula
    · exact fun _ _ _ _ x y => (PSet.Mem.congr_left (pairSet_congr y x)).mp
    · exact fun _ hj _ hx _ hy => inv (o.trans hi hj) hx hy
    · intro x hx
      obtain ⟨j,hj,e⟩ := all _ hx
      rcases o.linear j hj i hi with t|t|t
      · exact ⟨_,t,e⟩
      · exact (m ⟨_,hx,(PSet.Mem.congr_left (pairSet_congr (.refl _) t)).mp e⟩).elim
      obtain ⟨_,hy,_,a⟩ := (r.matching _ hx _ hj e).2 _ t
      exact (m ⟨_,hy,a⟩).elim
  refine ⟨_,hf,one,?_,onto,fun _ hi _ hx _ hy => inv hi hx hy⟩
  intro x hx
  by_contra miss
  have xk := inc hx
  have xv := d.trans hk xk
  apply init _ xk
  apply d.map_bound xv hk (fun y i => y ∈ Y ∧ pairSet y i ∈ F)
  · unfold Binary; ground_formula
  · exact fun _ _ _ _ a b t => ⟨(PSet.Mem.congr_left a).mp t.1,
      (PSet.Mem.congr_left (pairSet_congr a b)).mp t.2⟩
  · exact fun _ _ _ hi _ hj h t => one _ h.1 _ hi _ hj h.2 t.2
  · intro i hi
    obtain ⟨y,hy,e⟩ := onto _ hi
    rcases l.linear _ hy _ hx with t|t|t
    · exact ⟨_,(u _ (inc hy) _ xk).mp t,hy,e⟩
    · exact (miss ⟨_,hi,(PSet.Mem.congr_left (pairSet_congr t (.refl _))).mp e⟩).elim
    obtain ⟨_,hj,a⟩ := (r.matching _ hy _ hi e).1 _ hx t
    exact (miss ⟨_,o.trans hi hj,a⟩).elim

end IU1794.Extension.Internal.Ordinary.Total
end
