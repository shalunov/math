import IU13BRankRefine

/-! Internal recursion. At length n the row stores a set of ordinals
and a word of length n. The sets shrink and the words grow. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
open IU16410.ZFCModel.D

def node (M : ZFCModel.{u}) (o O E z : M.obj) :=
  ∃ n D s, Row M z n D s ∧ M.mem n o ∧ M.sub D O ∧ M.Map s n o ∧ rich M O E D s ∧
    ∀ α, M.mem α D → realizes M E s α

def advance (M : ZFCModel.{u}) (e x y : M.obj) :=
  ∃ n D s m B u c V, Row M x n D s ∧ Row M y m B u ∧ m = M.succ n ∧
    M.sub B D ∧ M.sub s u ∧ M.atPair e n c ∧ M.mem V c ∧ M.sub B V

theorem nodes (M : ZFCModel.{u}) (E : M.obj) :
    ∃ J, ∀ z, M.mem z J ↔ node M M.omega M.omegaOne E z := by
  obtain ⟨F,w,_⟩ := count_words M
  obtain ⟨I,p⟩ := M.cartesian (M.power M.omegaOne) F
  obtain ⟨Y,q⟩ := M.cartesian M.omega I
  obtain ⟨J,k⟩ := M.cut Y (push M.omega (push M.omegaOne (M.env E)))
    (fun a => node M (a 1) (a 2) (a 3) (a 0))
    (by unfold node
        repeat first | apply def_row | apply dRich | apply dRealizes | apply ZFCModel.D.atom | apply ZFCModel.D.some |
          apply ZFCModel.D.graph | apply ZFCModel.D.both | apply ZFCModel.D.sub | apply ZFCModel.D.every | apply ZFCModel.D.imp)
  refine ⟨J,fun z => ⟨fun m => ((k _).mp m).2,fun m => (k _).mpr ⟨?_,m⟩⟩⟩
  obtain ⟨n,U,s,⟨_,rfl,rfl⟩,hn,u,g,_⟩ := m
  exact (q _).mpr ⟨_,_,hn,(p _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr u,
    (w _).mpr ⟨n,hn,g⟩,rfl⟩,rfl⟩

theorem chooser (c : family M d E H) (v : Book M M.omega M.omegaOne K)
    (m : M.Map e M.omega K) (k : ∀ z, M.mem z J ↔ node M M.omega M.omegaOne E z) :
    ∃ f, M.Map f J J ∧ ∀ z, M.mem z J → advance M e z (M.app f z) := by
  obtain ⟨R,q⟩ := M.relate J J (M.env e) (fun a => advance M (a 2) (a 0) (a 1))
    (by unfold advance
        repeat first | apply def_row | apply ZFCModel.D.atom | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.succEq |
          apply ZFCModel.D.sub | apply ZFCModel.D.atPair)
  change M.Rel J J R (advance M e) at q
  apply select q
  intro z hz
  obtain ⟨n,U,s,l,hn,u,g,h,_⟩ := (k z).mp hz
  obtain ⟨B,w,a,t,b,⟨V,j,p⟩,r,y⟩ := refinement c u h (v.2 _ (m.2 _ hn).1) g hn
  exact ⟨_,(k _).mpr ⟨_,_,_,⟨_,rfl,rfl⟩,M.laws.infinity.1.2 _ hn,
    fun _ x => u _ (a _ x),t,r,y⟩,n,U,s,_,B,w,_,V,l,⟨_,rfl,rfl⟩,rfl,a,b,(m.2 _ hn).2,j,p⟩

structure orbit (M : ZFCModel.{u}) (E e u J A : M.obj) : Prop where
  graph : M.Map u M.omega J
  rows : ∀ z, M.mem z J ↔ node M M.omega M.omegaOne E z
  start : PairAt M u M.empty A M.empty
  next : ∀ i, M.mem i M.omega → advance M e (M.app u i) (M.app u (M.succ i))

theorem make_orbit (c : family M d E H) (v : Book M M.omega M.omegaOne K)
    (m : M.Map e M.omega K) (a : M.sub A M.omegaOne) (l : ¬M.AtMost A M.omega) :
    ∃ J u, orbit M E e u J A := by
  obtain ⟨J,k⟩ := nodes M E
  obtain ⟨f,w,b⟩ := chooser c v m k
  have empty (e : M.obj) : descending M e M.empty :=
    ⟨fun _ _ p => (M.laws.empty_spec _ p).elim,
      fun _ _ _ _ _ _ p => (M.laws.empty_spec _ p).elim⟩
  obtain ⟨_,q⟩ := c.maps
  have firstNode : M.mem (M.ordered M.empty (M.ordered A M.empty)) J := by
    refine (k _).mpr ⟨_,_,_,⟨_,rfl,rfl⟩,M.laws.infinity.1.1,a,
      ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩,?_,
      fun _ h => ⟨_,(q.2 _ (a _ h)).2,empty _⟩⟩
    intro β hβ
    obtain ⟨α,hα,t⟩ : ∃ α, M.mem α A ∧ M.mem β α := by
      apply Classical.byContradiction
      intro no
      obtain ⟨γ,hγ,j⟩ := larger (first M) hβ
      apply l
      refine trans (sub_bound ?_) (below_one hγ)
      intro α hα
      rcases (first M).1.1.2.2 _ _ (a _ hα) hβ with h|h|h
      · exact h.symm ▸ j
      · exact (first M).1.1.2.1 _ hγ _ j _ h
      · exact (no ⟨α,hα,h⟩).elim
    exact ⟨_,hα,_,(q.2 _ (a _ hα)).2,empty _,t,fun _ _ _ g => (M.laws.empty_spec _ g).elim⟩
  obtain ⟨u,h,r⟩ := M.iterate w firstNode
  refine ⟨J,u,h,k,⟨_,r.1,_,rfl,rfl⟩,?_⟩
  intro i hi
  rw [M.run_eval w h r i hi]
  exact b _ (h.2 _ hi).1

end IU13B.ModelBT.Wadge.Rank
