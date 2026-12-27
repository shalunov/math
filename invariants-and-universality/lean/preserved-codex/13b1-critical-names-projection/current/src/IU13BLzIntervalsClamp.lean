import IU13BLzIntervalsSegment

/-! A continuous interval test extends to the line by the two constant
endpoint values, also for a singleton interval. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {I t r b f g a c x y v : M.obj}

theorem weak_strict (l : L.Valid) (h : L.le x y) (k : L.lt y v) : L.lt x v := by
  rcases h with rfl|h
  · exact k
  · exact chain_lt l h k

theorem strict_weak (l : L.Valid) (h : L.lt x y) (k : L.le y v) : L.lt x v := by
  rcases k with rfl|k
  · exact h
  · exact chain_lt l h k

theorem clamp_cont (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem a L.X) (hc : M.mem c L.X) (s : Segment M L.X L.order a c I)
    (u : Subspace M I t r) (m : Clamp M L a c I f) :
    Cont M L.X t I r f := by
  refine ⟨m.map,?_⟩
  intro U hu
  obtain ⟨V,hv,w⟩ := (u _).mp hu
  obtain ⟨D,d,p⟩ := inverse_set (M := M) f L.X U
  have q : Pre M L.X f U D := fun x =>
    ⟨fun e => ⟨d _ e,(inv_iff m.map (d _ e)).mp ((p _ (d _ e)).mp e)⟩,
      fun e => (p _ e.1).mpr ((inv_iff m.map e.1).mpr e.2)⟩
  refine ⟨D,(top _).mpr ⟨d,?_⟩,q⟩
  intro z hz
  obtain ⟨h,z'⟩ := (q _).mp hz
  by_cases i : M.mem z I
  · rw [m.fixed _ i] at z'
    obtain ⟨d₁,d₂,h₁,h₂,e₁,e₂,k⟩ := ((top _).mp hv).2 _ ((w _).mp z').2
    obtain ⟨_,i₁,i₂⟩ := (s _).mp i
    refine ⟨_,_,h₁,h₂,e₁,e₂,fun y hy l' r' =>
      (q _).mpr ⟨hy,(w _).mpr ⟨(m.map.2 _ hy).1,?_⟩⟩⟩
    by_cases j : M.mem y I
    · rw [m.fixed _ j]
      exact k _ hy l' r'
    rcases outside l ha hc s hy j with v'|v'
    · rw [m.left _ hy v']
      exact k _ ha (chain_lt l l' v') (weak_strict l i₁ e₂)
    · rw [m.right _ hy v']
      exact k _ hc (strict_weak l e₁ i₂) (chain_lt l v' r')
  · obtain ⟨⟨x',hx,lo⟩,⟨y',hy,hi⟩⟩ := neighbors l h
    rcases outside l ha hc s h i with v'|v'
    · rw [m.left _ h v'] at z'
      refine ⟨_,_,hx,ha,lo,v',fun y a' _ w' => (q _).mpr ⟨a',?_⟩⟩
      rw [m.left _ a' w']
      exact z'
    · rw [m.right _ h v'] at z'
      refine ⟨_,_,hc,hy,v',hi,fun y a' w' _ => (q _).mpr ⟨a',?_⟩⟩
      rw [m.right _ a' w']
      exact z'

theorem extend_test (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem a L.X) (hc : M.mem c L.X) (le : L.le a c)
    (s : Segment M L.X L.order a c I) (u : Subspace M I t r)
    (hg : Continuous M I r g) :
    ∃ h, Continuous M L.X t h ∧ (∀ x, M.mem x I → M.app h x = M.app g x) ∧
      (∀ x, M.mem x L.X → L.lt x a → M.app h x = M.app g a) ∧
      (∀ x, M.mem x L.X → L.lt c x → M.app h x = M.app g c) := by
  obtain ⟨F,m⟩ := exists_clamp l ha hc le s
  obtain ⟨j,inc,k⟩ := inclusion (X := L.X) u (fun _ h => ((s _).mp h).1)
  obtain ⟨H,d,e⟩ := composition (clamp_cont l top ha hc s u m) (show Cont M I r I r g from hg)
  obtain ⟨h,q,p⟩ := composition d inc
  have read (y) (hy : M.mem y L.X) : M.app h y = M.app g (M.app F y) := by
    rw [p _ hy,k _ (d.1.2 _ hy).1,e _ hy]
  exact ⟨h,q,fun y hy => by rw [read _ ((s _).mp hy).1,m.fixed _ hy],
    fun y hy x' => by rw [read _ hy,m.left _ hy x'],
    fun y hy x' => by rw [read _ hy,m.right _ hy x']⟩

end IU13B.ModelBT.Line.Intervals
