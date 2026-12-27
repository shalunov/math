import OrderMatching1794

/-! Internal maximal matching in a fixed product. Taking its domain and
range needs only bounded separation and the ground power set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {L : Obj.{u}}

structure RankPool (V K M T H : Obj.{u}) : Prop where
  prod : T ∈ V
  cart : Cartesian K M T
  codes : H ∈ V
  power : FullSubsets V T H

theorem Ground.rank_pool (d : Ground V) (hk : K ∈ V) (hm : M ∈ V) :
    ∃ T H, RankPool V K M T H := by
  obtain ⟨T,ht,h⟩ := d.product hk hm
  obtain ⟨H,hh,p⟩ := d.power ht
  exact ⟨_,_,ht,h,hh,p⟩

structure Ranking (V S L M H F : Obj.{u}) : Prop where
  inside : F ∈ V
  matching : Matching S L M F
  rank : ∀ x i, pairSet x i ∈ F ↔ Ranks S L M H x i
  step : ∀ x ∈ S, ∀ i ∈ M, Stage S L F x i → pairSet x i ∈ F

theorem RankPool.maximal (p : RankPool V K M T H) (d : Ground V)
    (hm : M ∈ V) (hs : S ∈ V) (sub : S ⊆ K) (hl : L ∈ V) :
    ∃ F, Ranking V S L M H F := by
  have fm : Formula V (Matching S L M) := by unfold Matching Stage Before; ground_formula
  obtain ⟨A,ha,m⟩ := d.sep p.codes _ fm
  obtain ⟨F,hf,r⟩ := d.union ha
  have le (a) (h : a ∈ A) : a ⊆ F :=
    PSet.subset_iff.mpr fun _ b => (r _).mpr ⟨_,h,b⟩
  have mat : Matching S L M F := by
    intro x hx i hi b
    obtain ⟨u,hu,v⟩ := (r _).mp b
    exact (((m u).mp hu).2 _ hx _ hi v).mono (le u hu)
  have sub' : F ⊆ T := by
    apply PSet.subset_iff.mpr
    intro x hx
    obtain ⟨_,hu,b⟩ := (r _).mp hx
    exact PSet.subset_iff.mp ((p.power _ (d.trans ha hu)).mp ((m _).mp hu).1) b
  refine ⟨_,hf,mat,fun x i => ?_,?_⟩
  · rw [r]
    exact exists_congr fun a => (and_congr_left' (m a)).trans and_assoc
  intro x hx i hi step
  obtain ⟨W,hw,w⟩ := d.adjoin hf (d.ordered (d.trans hs hx) (d.trans hm hi))
  have sw : W ⊆ T := by
    apply PSet.subset_iff.mpr
    intro z hz
    rcases (w _).mp hz with h|h
    · exact PSet.subset_iff.mp sub' h
    · exact (p.cart _).mpr ⟨_,PSet.subset_iff.mp sub hx,_,hi,h⟩
  have fw : F ⊆ W := PSet.subset_iff.mpr fun _ h => (w _).mpr (.inl h)
  have mw : Matching S L M W := by
    intro y hy j hj e'
    apply Stage.mono _ fw
    rcases (w _).mp e' with h|h
    · exact mat _ hy _ hj h
    obtain ⟨ey,ej⟩ := groundPair_inj h
    simpa only [Stage,Before,PSet.Mem.congr_left (pairSet_congr (.refl _) ey),
      PSet.Mem.congr_right ej] using step
  exact (r _).mpr ⟨_,(m _).mpr ⟨(p.power _ hw).mpr sw,mw⟩,(w _).mpr (.inr (.refl _))⟩

theorem Ranking.compare (r : Ranking V S L M H F) (l : Arrangement S L)
    (d : OrdinalDomain M) :
    (∀ x ∈ S, ∃ i ∈ M, pairSet x i ∈ F) ∨ (∀ i ∈ M, ∃ x ∈ S, pairSet x i ∈ F) := by
  by_contra nh
  obtain ⟨a,b⟩ := not_or.mp nh
  obtain ⟨x,hx,miss,least⟩ := l.least (fun x => ¬∃ i ∈ M, pairSet x i ∈ F)
    (by by_contra! h; exact a fun x hx => h _ hx)
  have ex : ∃ i ∈ M, ¬∃ x ∈ S, pairSet x i ∈ F := by
    by_contra! h
    exact b fun i hi => h _ hi
  obtain ⟨i,⟨hi,mi⟩,min'⟩ := PSet.mem_wf.has_min
    {i : Obj.{u} | i ∈ M ∧ ¬∃ x ∈ S, pairSet x i ∈ F} ex
  apply miss
  refine ⟨_,hi,r.step _ hx _ hi ⟨?_,?_⟩⟩
  · intro y hy le
    obtain ⟨j,hj,he⟩ := not_not.mp (least _ hy le)
    rcases d.linear j hj i hi with u|u|u
    · exact ⟨_,u,he⟩
    · exact (mi ⟨_,hy,(PSet.Mem.congr_left (pairSet_congr (.refl _) u)).mp he⟩).elim
    obtain ⟨_,hz,_,e'⟩ := (r.matching _ hy _ hj he).2 _ u
    exact (mi ⟨_,hz,e'⟩).elim
  · intro j ji
    have hj := d.trans hi ji
    have ex' : ∃ y ∈ S, pairSet y j ∈ F := by
      by_contra hn
      exact min' j ⟨hj,hn⟩ ji
    obtain ⟨y,hy,he⟩ := ex'
    rcases l.linear y hy x hx with u|u|u
    · exact ⟨_,hy,u,he⟩
    · exact (miss ⟨_,hj,(PSet.Mem.congr_left (pairSet_congr u (.refl _))).mp he⟩).elim
    obtain ⟨_,kj,e'⟩ := (r.matching _ hy _ hj he).1 _ hx u
    exact (miss ⟨_,d.trans hj kj,e'⟩).elim

end IU1794.Extension.Internal.Ordinary.Total
end
