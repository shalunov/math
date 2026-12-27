import IU13BGmCode

/-! Literal IF payoffs and their equivalence to the WF games on binary
inputs. The two games, spaces, codes and maps all use one model. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {P A W D' I t F d Y : M.obj}

theorem change_target (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (c : complement M P A D') (i : complement M (M.power M.omega) W I)
    (hx : real M x) :
    winII M M.omega W A x e u v ↔ winII M M.omega I D' x e u v := by
  have eq (a b) (h : output M M.omega e u v a b) :
      (M.mem x W ↔ M.atPair A a b) ↔ (M.mem x I ↔ M.atPair D' a b) := by
    obtain ⟨_,_,l,r⟩ := h
    have m := (z _).mpr ⟨a,b,(M.laws.power_spec _ _).mpr l.1,(M.laws.power_spec _ _).mpr r.1,rfl⟩
    constructor
    · intro q
      exact ⟨fun j => (c _).mpr ⟨m,fun k => ((i _).mp j).2 (q.mpr k)⟩,
        fun j => (i _).mpr ⟨hx,fun k => ((c _).mp j).2 (q.mp k)⟩⟩
    · intro q
      exact ⟨fun j => Classical.byContradiction fun k =>
          ((i _).mp (q.mpr ((c _).mpr ⟨m,k⟩))).2 j,
        fun j => Classical.byContradiction fun k =>
          ((c _).mp (q.mp ((i _).mpr ⟨hx,k⟩))).2 j⟩
  exact ⟨fun ⟨a,b,h,q⟩ => ⟨a,b,h,(eq a b h).mp q⟩,
    fun ⟨a,b,h,q⟩ => ⟨a,b,h,(eq a b h).mpr q⟩⟩

theorem change_game (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (c : complement M P A D') (i : complement M (M.power M.omega) W I)
    (h : determined M I D') : determined M W A := by
  rcases h with ⟨S,k,s⟩|⟨H,U,V,k,l,m,s⟩
  · exact .inl ⟨S,k,fun _ _ _ _ hx he hu hv a b e q =>
      s _ _ _ _ hx he hu hv a b e ((change_target z c i hx).mp q)⟩
  · exact .inr ⟨H,U,V,k,l,m,fun _ _ _ _ hx he hu hv e =>
      (change_target z c i hx).mpr (s _ _ _ _ hx he hu hv e)⟩

theorem reversed (a : M.sub A P) (c : complement M P A D') : complement M P D' A := by
  intro x
  exact ⟨fun j => ⟨a _ j,fun k => ((c _).mp k).2 j⟩,
    fun h => Classical.byContradiction fun k => h.2 ((c _).mpr ⟨h.1,k⟩)⟩

theorem IF_receiver (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ U, M.mem U t ↔ CantorOpen M U) (y : Baire M Y)
    (w : words M F) (k : M.Map d F M.omega) (s : WF M F d W)
    (a : M.sub A P) (c : complement M P A D') (i : complement M (M.power M.omega) W I)
    (g : determined M I A) (g' : determined M I D')
    (l : ¬toSquare M P t W A) (l' : ¬toSquare M P t W D') :
    analytic M P t Y A ∧ analytic M P t Y D' :=
  two_projections z p y w k s a c (change_game z c i g') (change_game z (reversed a c) i g) l l'

theorem simultaneous (M : ZFCModel.{u}) :
    ∃ P t B Y F d W I, M.Product (M.power M.omega) (M.power M.omega) P ∧
      (∀ U, M.mem U t ↔ CantorOpen M U) ∧ Generated M (M.power M.omega) t B ∧
      Baire M Y ∧ words M F ∧ M.Map d F M.omega ∧ M.InjOn d F ∧ M.Onto d F M.omega ∧
      WF M F d W ∧ complement M (M.power M.omega) W I ∧
      ∀ A, M.sub A P → ∃ D' R R', complement M P A D' ∧
        coded_payoff M P I A R ∧ coded_payoff M P I D' R' ∧
        (determined M I A → determined M I D' → ¬toSquare M P t W A → ¬toSquare M P t W D' →
          analytic M P t Y A ∧ analytic M P t Y D') := by
  obtain ⟨P,z⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨t,B,p,q⟩ := cantor_events M
  obtain ⟨Y,y⟩ := M.map_space M.omega M.omega
  obtain ⟨F,w,d,k,j,o⟩ := number_words M
  obtain ⟨W,s⟩ := tree_set M F d
  obtain ⟨I,i⟩ := M.cut (M.power M.omega) (M.env W)
    (fun s => ¬ M.mem (s 0) (s 1)) (by int16410)
  refine ⟨P,t,B,Y,F,d,W,I,z,p,q,y,w,k,j,o,s,i,?_⟩
  intro A a
  obtain ⟨D',R,R',c,u,v⟩ := both_payoffs z I A
  exact ⟨D',R,R',c,u,v,IF_receiver z p y w k s a c i⟩

end IU13B.ModelBT.Wadge
