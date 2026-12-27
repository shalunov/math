import InternalRanks1794

/-! An explicit ordinal strictly below M covers each support. Ranks are
read from a common pool, so a whole ground array can be numbered uniformly. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {L : Obj.{u}}

theorem Ranking.shrink (r : Ranking V Y L M H F) (l : Arrangement Y L)
    (d : OrdinalDomain M) (le : ¬SetAtMost V M Y) :
    ∃ i ∈ M, ∀ y ∈ Y, ∃ j ∈ i, Ranks Y L M H y j := by
  have one := r.matching.single l d
  have miss : ¬∀ i ∈ M, ∃ y ∈ Y, pairSet y i ∈ F :=
    fun h => le ⟨_,r.inside,one,h⟩
  obtain ⟨i,n⟩ := not_forall.mp miss
  obtain ⟨hi,mi⟩ := Classical.not_imp.mp n
  refine ⟨_,hi,fun y hy => ?_⟩
  obtain ⟨j,hj,e'⟩ := (r.compare l d).resolve_right miss _ hy
  rcases d.linear j hj i hi with h|h|h
  · exact ⟨_,h,(r.rank _ _).mp e'⟩
  · exact (mi ⟨_,hy,(PSet.Mem.congr_left (pairSet_congr (.refl _) h)).mp e'⟩).elim
  obtain ⟨_,hz,_,he⟩ := (r.matching _ hy _ hj e').2 _ h
  exact (mi ⟨_,hz,he⟩).elim

def PossibleRow (C K t j Y : Obj.{u}) :=
  (∀ y ∈ Y, y ∈ K) ∧ ∀ y ∈ K, y ∈ Y ↔ ∃ p ∈ C, tag3 j y p ∈ t

theorem PossibleRow.ext (h : PossibleRow C K t j Y) (m : PossibleRow C K t j Z) :
    Y.Equiv Z := by
  apply PSet.Mem.ext
  exact fun y => ⟨fun hy => (m.2 _ (h.1 _ hy)).mpr ((h.2 _ (h.1 _ hy)).mp hy),
    fun hz => (h.2 _ (m.1 _ hz)).mpr ((m.2 _ (m.1 _ hz)).mp hz)⟩

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

theorem Context.short_row (l : Context V C R g e k) (c : Catalogue V C R K D E)
    (ord : OrdinalDomain K) (init : SetInitial V K)
    (hm : M ∈ V) (om : OrdinalDomain M) (co : Cofinal V M K)
    (pool : RankPool V K M T H) (hl : L ∈ V) (lin : Arrangement K L)
    (hj : J ∈ V) (ht : t ∈ V) (h : Decision J K g t f k) (x) (hx : x ∈ J) :
    ∃ Y ∈ V, PossibleRow C K t x Y ∧
      ∃ i ∈ M, ∀ y ∈ Y, ∃ j ∈ i, Ranks Y L M H y j := by
  obtain ⟨F,hF,u,r⟩ := l.row_graph c.colors ht (l.d.trans hj hx) h hx
  obtain ⟨Y,hy,s⟩ := l.d.support l.c c.colors hF
  have sub : Y ⊆ K := PSet.subset_iff.mpr fun _ h => ((s _).mp h).1
  obtain ⟨_,w⟩ := pool.maximal l.d hm hy sub hl
  refine ⟨_,hy,⟨fun _ h => PSet.subset_iff.mp sub h,?_⟩,w.shrink (lin.restrict sub)
    om (l.narrow c ord init hm co hF u hy s)⟩
  intro y hy
  rw [s,and_iff_right hy]
  exact exists_congr fun _ => and_congr_right fun hp => r _ hp _ hy

theorem Ranks.move {z w : Obj.{u}} (h : Ranks Y L M H x i)
    (e' : Y.Equiv Z) (ex : x.Equiv z) (ei : i.Equiv w) : Ranks Z L M H z w := by
  obtain ⟨F,hf,t,e⟩ := h
  refine ⟨_,hf,?_,(PSet.Mem.congr_left (pairSet_congr ex ei)).mp e⟩
  simpa only [Matching,Stage,PSet.Mem.congr_right e'] using t

end IU1794.Extension.Internal.Ordinary.Total
end
