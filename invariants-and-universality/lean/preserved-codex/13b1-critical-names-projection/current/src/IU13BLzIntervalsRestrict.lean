import IU13BLzIntervalsClamp

/-! Restriction preserves the precise section and continuous graph tests. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {I t r b d a c A D P Q : M.obj}

theorem square_restrict (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (ha : M.mem a L.X) (hc : M.mem c L.X) (le : L.le a c)
    (s : Segment M L.X L.order a c I) (u : Subspace M I t r) (C : Generated M I r d)
    (p : M.Product I I Q) (w : Part M Q A D) (sects : Sections M L.X b A)
    (tests : Tests M L.X t b A) :
    M.sub D Q ∧ Sections M I d D ∧ Tests M I r d D := by
  have sub (z) (m : M.mem z I) := ((s _).mp m).1
  obtain ⟨j,i,j'⟩ := inclusion u sub
  refine ⟨fun _ k => ((w _).mp k).1,?_,?_⟩
  · intro x hx
    obtain ⟨V,m,k⟩ := sects x (sub _ hx)
    obtain ⟨U,h,e⟩ := pull C B i m
    refine ⟨U,h,fun y => (e y).trans (and_congr_right ?_)⟩
    intro hy
    rw [j' _ hy,k]
    exact ⟨fun a' => (w _).mpr ⟨(p _).mpr ⟨x,y,hx,hy,rfl⟩,a'.2⟩,
      fun a' => ⟨sub _ hy,((w _).mp a').2⟩⟩
  · intro g hg
    obtain ⟨f,hf,n,_⟩ := extend_test l top ha hc le s u hg
    obtain ⟨V,m,k⟩ := tests _ hf
    obtain ⟨U,h,e⟩ := pull C B i m
    refine ⟨U,h,fun x => (e x).trans (and_congr_right ?_)⟩
    intro hx
    rw [j' _ hx,k,n _ hx]
    exact ⟨fun a' => (w _).mpr ⟨(p _).mpr ⟨x,_,hx,(hg.1.2 _ hx).1,rfl⟩,a'.2⟩,
      fun a' => ⟨sub _ hx,((w _).mp a').2⟩⟩

theorem away (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem a L.X) (hc : M.mem c L.X) (s : Segment M L.X L.order a c I)
    {x : M.obj} (hx : M.mem x L.X) (k : ¬M.mem x I) :
    ∃ V, M.mem V t ∧ M.mem x V ∧ ∀ z, M.mem z V → ¬M.mem z I := by
  obtain ⟨⟨i,m,r'⟩,⟨j,n,s'⟩⟩ := neighbors l hx
  rcases outside l ha hc s hx k with h|h
  · obtain ⟨U,u,e⟩ := int_open l top m ha
    exact ⟨U,u,(e _).mpr ⟨hx,r',h⟩,fun _ w y =>
      not_back l ((e _).mp w).2.2 ((s _).mp y).2.1⟩
  · obtain ⟨U,u,e⟩ := int_open l top hc n
    exact ⟨U,u,(e _).mpr ⟨hx,h,s'⟩,fun _ w y =>
      not_back l ((e _).mp w).2.1 ((s _).mp y).2.2⟩

theorem square_closed (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem a L.X) (hc : M.mem c L.X) (s : Segment M L.X L.order a c I)
    (hp : M.Product L.X L.X P) (hq : M.Product I I Q) :
    BorelSquare M P t Q := by
  have sub : M.sub Q P := by
    intro z m
    obtain ⟨x,y,hx,hy,e⟩ := (hq _).mp m
    exact (hp _).mpr ⟨x,y,((s _).mp hx).1,((s _).mp hy).1,e⟩
  obtain ⟨U,h⟩ := difference (M := M) P Q
  have o : OpenSquare M P t U := by
    refine ⟨fun _ e => ((h _).mp e).1,?_⟩
    intro x y e
    obtain ⟨i,n⟩ := (h _).mp e
    obtain ⟨hx,hy⟩ := pair_mem hp i
    by_cases m : M.mem x I
    · have k : ¬M.mem y I := fun z => n ((hq _).mpr ⟨_,_,m,z,rfl⟩)
      obtain ⟨V,v,p,w⟩ := away l top ha hc s hy k
      exact ⟨_,_,full_open l top,v,hx,p,fun u z hu hz =>
        (h _).mpr ⟨(hp _).mpr ⟨_,_,hu,((top _).mp v).1 _ hz,rfl⟩,
          fun e' => w z hz (pair_mem hq e').2⟩⟩
    · obtain ⟨V,v,p,w⟩ := away l top ha hc s hx m
      exact ⟨_,_,v,full_open l top,p,hy,fun u z hu hz =>
        (h _).mpr ⟨(hp _).mpr ⟨_,_,((top _).mp v).1 _ hu,hz,rfl⟩,
          fun e' => w u hu (pair_mem hq e').1⟩⟩
  refine ⟨sub,fun S σ op => ?_⟩
  obtain ⟨D',m,d'⟩ := σ.compl U (op _ o)
  have e : D' = Q := by
    apply M.laws.ext
    intro z
    rw [d',h]
    exact ⟨fun r' => Classical.byContradiction fun k => r'.2 ⟨r'.1,k⟩,
      fun q => ⟨sub _ q,fun f => f.2 q⟩⟩
  exact e ▸ m

theorem lift_square (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem a L.X) (hc : M.mem c L.X) (le : L.le a c)
    (s : Segment M L.X L.order a c I) (u : Subspace M I t r)
    (hp : M.Product L.X L.X P) (hq : M.Product I I Q)
    (h : BorelSquare M Q r D) : BorelSquare M P t D := by
  obtain ⟨f,m⟩ := exists_clamp l ha hc le s
  obtain ⟨W,w,p⟩ := square_pull hp hq (clamp_cont l top ha hc s u m) h
  have q := square_closed l top ha hc s hp hq
  refine ⟨fun _ z => q.1 _ (h.1 _ z),fun S σ op => ?_⟩
  obtain ⟨R,i,e⟩ := event_meet σ (q.2 _ σ op) (w.2 _ σ op)
  have eq : R = D := by
    apply square_ext hq (fun _ y => ((e _).mp y).1) h.1
    intro x y hx hy
    have k := p x y ((s x).mp hx).1 ((s y).mp hy).1
    rw [m.fixed _ hx,m.fixed _ hy] at k
    exact (e _).trans (Iff.trans ⟨And.right,fun n => ⟨(hq _).mpr ⟨_,_,hx,hy,rfl⟩,n⟩⟩ k)
  exact eq ▸ i

end IU13B.ModelBT.Line.Intervals
