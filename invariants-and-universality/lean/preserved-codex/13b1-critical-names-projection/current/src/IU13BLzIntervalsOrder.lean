import IU13BLzIntervalsTransport

/-! Order-isomorphism continuity on the real field and restriction to
its subspaces. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t r u f g X Y I J a c : M.obj}

def Increasing (M : ZFCModel.{u}) (L : Line M) (f : M.obj) : Prop :=
  ∀ x y, M.mem x L.X → M.mem y L.X → L.lt x y → L.lt (M.app f x) (M.app f y)

theorem increasing_inj (l : L.Valid) (h : Increasing M L f) : M.InjOn f L.X := by
  intro x y hx hy e
  rcases l.total _ _ hx hy with z|z|z
  · exact z
  · exact (not_back l (h _ _ hx hy z) (.inl e.symm)).elim
  · exact (not_back l (h _ _ hy hx z) (.inl e)).elim

theorem increasing_cont (l : L.Valid) (top : ∀ W, M.mem W t ↔ L.Open W)
    (m : M.Map f L.X L.X) (h : Increasing M L f) (s : M.Onto f L.X L.X) :
    Cont M L.X t L.X t f := by
  have back (x y) (hx : M.mem x L.X) (hy : M.mem y L.X) (lt : L.lt (M.app f x) (M.app f y)) :
      L.lt x y := by
    rcases l.total _ _ hx hy with rfl|z|z
    · exact (not_back l lt (.inl rfl)).elim
    · exact z
    · exact (not_back l lt (.inr (h _ _ hy hx z))).elim
  refine ⟨m,?_⟩
  intro V v
  obtain ⟨U,d,q⟩ := inverse_set (M := M) f L.X V
  have pre : Pre M L.X f V U := fun z =>
    ⟨fun n => ⟨d _ n,(inv_iff m (d _ n)).mp ((q _ (d _ n)).mp n)⟩,
      fun n => (q _ n.1).mpr ((inv_iff m n.1).mpr n.2)⟩
  refine ⟨U,(top _).mpr ⟨d,?_⟩,pre⟩
  intro x hx
  obtain ⟨a',z⟩ := (pre _).mp hx
  obtain ⟨p,k,hp,hk,e,w,j⟩ := ((top _).mp v).2 _ z
  obtain ⟨y,hy,rfl⟩ := s _ hp
  obtain ⟨y',hy',rfl⟩ := s _ hk
  exact ⟨y,y',hy,hy',back _ _ hy a' e,back _ _ a' hy' w,fun z' hz i i' =>
    (pre _).mpr ⟨hz,j _ (m.2 _ hz).1 (h _ _ hy hz i) (h _ _ hz hy' i')⟩⟩

theorem increasing_homeo (l : L.Valid) (top : ∀ W, M.mem W t ↔ L.Open W)
    (m : M.Map f L.X L.X) (h : Increasing M L f) (s : M.Onto f L.X L.X) :
    ∃ g, Homeo M L.X t L.X t f g ∧ Increasing M L g := by
  obtain ⟨g,k,_,sg,d⟩ := inverse m (increasing_inj l h) s
  have w (y) (hy : M.mem y L.X) : M.app f (M.app g y) = y := by
    obtain ⟨x,hx,rfl⟩ := s _ hy
    rw [d _ hx]
  have j : Increasing M L g := by
    intro x y hx hy p
    have a' := (k.2 _ hx).1
    have b' := (k.2 _ hy).1
    rcases l.total _ _ a' b' with e|e|e
    · exact (not_back l p (.inl ((w _ hy).symm.trans ((congrArg (M.app f) e.symm).trans
        (w _ hx))))).elim
    · exact e
    · have r' := h _ _ b' a' e
      rw [w _ hy,w _ hx] at r'
      exact (not_back l p (.inr r')).elim
  exact ⟨g,⟨increasing_cont l top m h s,increasing_cont l top k j sg,d,w⟩,j⟩

theorem restrict_map (m : Cont M X t X t f) (s : Subspace M I t r)
    (d : Subspace M J t u) (a' : M.sub I X) (k : ∀ z, M.mem z I → M.mem (M.app f z) J) :
    ∃ i, Cont M I r J u i ∧ ∀ z, M.mem z I → M.app i z = M.app f z := by
  obtain ⟨i,H⟩ := M.relate I J (M.env f) (fun b => M.atPair (b 2) (b 0) (b 1)) (by int16410)
  obtain ⟨hi,w⟩ := H.map (fun z hz =>
    ⟨_,k z hz,(m.1.2 _ (a' _ hz)).2,fun _ _ e => (map_at m.1 e).symm⟩)
  have p (z) (hz : M.mem z I) : M.app i z = M.app f z := (map_at m.1 (w _ hz)).symm
  refine ⟨i,⟨hi,?_⟩,p⟩
  intro V v
  obtain ⟨W,y,l⟩ := (d _).mp v
  obtain ⟨D,x,g'⟩ := m.2 _ y
  obtain ⟨E,e,j⟩ := sub_part s x
  refine ⟨E,e,fun z => (j _).trans (and_congr_right ?_)⟩
  intro hz
  rw [p _ hz,l,g']
  exact ⟨fun f' => ⟨k _ hz,f'.2⟩,fun f' => ⟨a' _ hz,f'.2⟩⟩

theorem restrict_homeo (m : Homeo M X t X t f g) (s : Subspace M I t r)
    (d : Subspace M J t u) (a' : M.sub I X) (b' : M.sub J X)
    (k : ∀ z, M.mem z I → M.mem (M.app f z) J)
    (v : ∀ z, M.mem z J → M.mem (M.app g z) I) :
    ∃ i j, Homeo M I r J u i j ∧ ∀ z, M.mem z I → M.app i z = M.app f z := by
  obtain ⟨i,hi,p⟩ := restrict_map m.fwd s d a' k
  obtain ⟨j,hj,q⟩ := restrict_map m.rev d s b' v
  refine ⟨i,j,⟨hi,hj,?_,?_⟩,p⟩
  · intro z h
    rw [p _ h,q _ (k _ h),m.left _ (a' _ h)]
  · intro z h
    rw [q _ h,p _ (v _ h),m.right _ (b' _ h)]

end IU13B.ModelBT.Line.Intervals
