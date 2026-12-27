import IU13BDyGaps

/-! At a point of the closed set at most one gap crosses each boundary of a given input interval. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

def Local (L : Line M) (x : M.obj) (P : M.obj → Prop) :=
  ∃ a b, L.lt a x ∧ L.lt x b ∧ ∀ y, L.lt a y → L.lt y b → P y

theorem meet {P Q : M.obj → Prop} (l : L.Valid) (h : Local L x P) (k : Local L x Q) :
    Local L x (fun y => P y ∧ Q y) := by
  obtain ⟨a,b,ax,xb,u'⟩ := h
  obtain ⟨c,d,cx,xd,v'⟩ := k
  have left : ∃ m, L.lt m x ∧ L.le a m ∧ L.le c m := by
    by_cases ac : L.lt a c
    · exact ⟨_,cx,.inr ac,.inl rfl⟩
    · exact ⟨_,ax,.inl rfl,to_left l (less l cx).1 (less l ax).1 ac⟩
  have right : ∃ m, L.lt x m ∧ L.le m b ∧ L.le m d := by
    by_cases bd : L.lt b d
    · exact ⟨_,xb,.inl rfl,.inr bd⟩
    · exact ⟨_,xd,to_left l (less l xd).2 (less l xb).2 bd,.inl rfl⟩
  obtain ⟨i,i',a',c'⟩ := left
  obtain ⟨j,j',b',d'⟩ := right
  exact ⟨_,_,i',j',fun y iy yj => ⟨u' y (weak_strict l a' iy) (strict_weak l yj b'),
    v' y (weak_strict l c' iy) (strict_weak l yj d')⟩⟩

theorem guard (l : L.Valid) (s : M.sub K L.X) (m : Joined L K f g)
    (kx : M.mem x K) (px : L.lt p (M.app g x)) (xq : L.lt (M.app g x) q)
    (P : M.obj → M.obj → Prop)
    (dis : ∀ a b c d, P a b → P c d → L.lt a d ∧ L.lt c b) :
    Local L x (fun y => ∀ a b, Hole M L.order K a b → P a b → L.lt a y → L.lt y b →
      L.lt p (M.app g y) ∧ L.lt (M.app g y) q) := by
  have mx := s _ kx
  obtain ⟨⟨i,_,ix⟩,⟨j,_,xj⟩⟩ := neighbors l mx
  by_cases exists' : ∃ a b, Hole M L.order K a b ∧ P a b
  · obtain ⟨a,b,h,k⟩ := exists'
    have a' := s _ h.1
    have b' := s _ h.2.1
    have local' : Local L x (fun y => L.lt a y → L.lt y b →
        L.lt p (M.app g y) ∧ L.lt (M.app g y) q) := by
      by_cases xa : L.lt x a
      · exact ⟨_,_,ix,xa,fun _ _ ya ay _ => (not_back l ya (.inr ay)).elim⟩
      by_cases bx : L.lt b x
      · exact ⟨_,_,bx,xj,fun _ by' _ _ yb => (not_back l by' (.inr yb)).elim⟩
      obtain ⟨u,h',e⟩ := m.2 _ _ h
      have eq : M.app g x = M.app u x := by
        rw [m.1 _ kx]
        rcases to_left l a' mx xa with rfl|ax
        · exact h'.2.2.1.symm
        rcases to_left l mx b' bx with rfl|xb
        · exact h'.2.2.2.1.symm
        · exact (h.2.2.2 _ kx ax xb).elim
      rw [eq] at px xq
      obtain ⟨c,d,cx,xd,rule⟩ := h'.2.1 x mx _ _ px xq
      refine ⟨_,_,cx,xd,?_⟩
      intro y cy yd ay yb
      rw [e y ay yb]
      exact rule y (less l cy).2 cy yd
    obtain ⟨r',s',u',v',q'⟩ := local'
    refine ⟨_,_,u',v',?_⟩
    intro y ry ys c d h' k'
    obtain ⟨rfl,rfl⟩ := hole_unique l h h' (dis _ _ _ _ k k').1 (dis _ _ _ _ k k').2
    exact q' _ ry ys
  exact ⟨_,_,ix,xj,fun _ _ _ a b h k => (exists' ⟨a,b,h,k⟩).elim⟩

theorem in_window (l : L.Valid) (w : Between L a b y)
    (ha : L.lt p a ∧ L.lt a q) (hb : L.lt p b ∧ L.lt b q) : L.lt p y ∧ L.lt y q := by
  rcases w with ⟨a',b'⟩|⟨a',b'⟩
  · exact ⟨strict_weak l ha.1 a',weak_strict l b' hb.2⟩
  · exact ⟨strict_weak l hb.1 a',weak_strict l b' ha.2⟩

theorem joined_regular (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sg : Segment M L.X L.order L.z L.o I) (h : Closed M L.X t K)
    (z : M.mem L.z K) (o : M.mem L.o K) (m : Joined L K f g)
    (w : Regular L K f) : Regular L I g := by
  intro x mx p q px xq
  by_cases kx : M.mem x K
  · have p' := px
    have q' := xq
    rw [m.1 _ kx] at p' q'
    obtain ⟨a,b,ax,xb,rule⟩ := w _ kx _ _ p' q'
    have gl := Dyad.guard l h.1 m kx px xq (fun i j => L.le i a ∧ L.lt a j)
      (fun _ _ _ _ u' v' => ⟨weak_strict l u'.1 v'.2,weak_strict l v'.1 u'.2⟩)
    have gr := Dyad.guard l h.1 m kx px xq (fun i j => L.lt i b ∧ L.le b j)
      (fun _ _ _ _ u' v' => ⟨strict_weak l u'.1 v'.2,strict_weak l v'.1 u'.2⟩)
    have mid : Local L x (fun y => L.lt a y ∧ L.lt y b) := ⟨_,_,ax,xb,fun _ i j => ⟨i,j⟩⟩
    obtain ⟨c,d,cx,xd,around'⟩ := meet l mid (meet l gl gr)
    refine ⟨_,_,cx,xd,?_⟩
    intro y my cy yd
    obtain ⟨⟨ay,yb⟩,left,right⟩ := around' y cy yd
    by_cases ky : M.mem y K
    · rw [m.1 _ ky]
      exact rule _ ky ay yb
    obtain ⟨i,j,k,iy,yj⟩ := gaps l top sg h z o my ky
    by_cases ai : L.lt a i
    · by_cases jb : L.lt j b
      · obtain ⟨g',n,e⟩ := m.2 _ _ k
        rw [e _ iy yj]
        exact in_window l (n.2.2.2.2 _ iy yj) (rule _ k.1 ai (chain_lt l iy yb))
          (rule _ k.2.1 (chain_lt l ay yj) jb)
      · exact right _ _ k ⟨chain_lt l iy yb,to_left l (less l yb).2 (less l yj).2 jb⟩ iy yj
    · exact left _ _ k ⟨to_left l (less l iy).1 (less l ay).1 ai,chain_lt l ay yj⟩ iy yj
  obtain ⟨a,b,k,ax,xb⟩ := gaps l top sg h z o mx kx
  obtain ⟨g',n,e⟩ := m.2 _ _ k
  rw [e _ ax xb] at px xq
  obtain ⟨c,d,cx,xd,h'⟩ := n.2.1 x (less l ax).2 _ _ px xq
  have local₁ : Local L x (fun y => L.lt a y ∧ L.lt y b) := ⟨_,_,ax,xb,fun _ i j => ⟨i,j⟩⟩
  have local₂ : Local L x (fun y => L.lt c y ∧ L.lt y d) := ⟨_,_,cx,xd,fun _ i j => ⟨i,j⟩⟩
  obtain ⟨i,j,ix,xj,w'⟩ := meet l local₁ local₂
  refine ⟨_,_,ix,xj,?_⟩
  intro y _ iy yj
  obtain ⟨⟨ay,yb⟩,cy,yd⟩ := w' y iy yj
  rw [e _ ay yb]
  exact h' _ (less l cy).2 cy yd

theorem extend (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sg : Segment M L.X L.order L.z L.o I) (sp : Subspace M I t r)
    (h : Closed M L.X t K) (ki : M.sub K I)
    (m : M.Map f K I) (w : Regular L K f) :
    ∃ g, Continuous M I r g ∧ ∀ x, M.mem x K → M.app g x = M.app f x := by
  have s : M.sub I L.X := fun _ n => ((sg _).mp n).1
  obtain ⟨A,u,k,d,a',z,v',p',j'⟩ := enlarge l top s h ki m w
    ((sg _).mpr ⟨l.zero,.inl rfl,.inr l.pos⟩)
  obtain ⟨D,v,q',i',b',o,u',w',e⟩ := enlarge l top s k d v' p'
    ((sg _).mpr ⟨l.one,.inr l.pos,.inl rfl⟩)
  obtain ⟨g,mg,t'⟩ := Dyad.join l top sg q' i' (b' _ z) o u'
  refine ⟨g,continuous_of l top sp mg (joined_regular l top sg q' (b' _ z) o t' w'),?_⟩
  intro x hx
  rw [t'.1 _ (b' _ (a' _ hx)),e _ (a' _ hx),j' _ hx]

end IU13B.ModelBT.Line.Dyad
