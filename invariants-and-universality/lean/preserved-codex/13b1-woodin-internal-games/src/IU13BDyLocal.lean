import IU13BDyChoice

/-! Pointwise interval continuity and adjoining closed-domain endpoints. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

def Regular (L : Line M) (K f : M.obj) :=
  ∀ x, M.mem x K → ∀ p q, L.lt p (M.app f x) → L.lt (M.app f x) q →
    ∃ a b, L.lt a x ∧ L.lt x b ∧ ∀ y, M.mem y K → L.lt a y → L.lt y b →
      L.lt p (M.app f y) ∧ L.lt (M.app f y) q

theorem regular_of (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M K t r) (m : Cont M K r L.X t f) : Regular L K f := by
  intro x hx p q hp hq
  obtain ⟨U,h,e⟩ := int_open l top (less l hp).1 (less l hq).2
  obtain ⟨V,v',k⟩ := m.2 _ h
  obtain ⟨W,w,j'⟩ := (sp _).mp v'
  have t' := (j' _).mp ((k _).mpr ⟨hx,(e _).mpr ⟨(m.1.2 _ hx).1,hp,hq⟩⟩)
  obtain ⟨a,b,_,_,a',b',p'⟩ := ((top _).mp w).2 _ t'.2
  exact ⟨a,b,a',b',fun y hy m' n' => ((e _).mp ((k _).mp
    ((j' _).mpr ⟨hy,p' _ (less l m').2 m' n'⟩)).2).2⟩

theorem continuous_of (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (m : M.Map f I I) (reg : Regular L I f) :
    Continuous M I r f := by
  refine ⟨m,?_⟩
  intro V hv
  obtain ⟨U,h,k⟩ := (sp _).mp hv
  obtain ⟨A,w⟩ := pre_set m V
  obtain ⟨W,z⟩ := M.cut L.X (push t (push I (M.env A)))
    (fun s => ∃ D, M.mem D (s 1) ∧ M.mem (s 0) D ∧
      ∀ y, M.mem y D → M.mem y (s 2) → M.mem y (s 3)) (by int16410)
  change ∀ x, M.mem x W ↔ M.mem x L.X ∧ ∃ D, M.mem D t ∧ M.mem x D ∧
      ∀ y, M.mem y D → M.mem y I → M.mem y A at z
  refine ⟨A,(sp _).mpr ⟨W,(top _).mpr ⟨fun _ n => ((z _).mp n).1,?_⟩,?_⟩,w⟩
  · intro x hx
    obtain ⟨_,D,d',e,j'⟩ := (z _).mp hx
    obtain ⟨a,b,ha,hb,a',b',p'⟩ := ((top _).mp d').2 _ e
    exact ⟨a,b,ha,hb,a',b',fun y my u' v' => (z _).mpr ⟨my,D,d',p' _ my u' v',j'⟩⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,j'⟩ := (w _).mp hx
    obtain ⟨p,q,_,_,p',q',d⟩ := ((top _).mp h).2 _ ((k _).mp j').2
    obtain ⟨a,b,a',b',n⟩ := reg x i _ _ p' q'
    obtain ⟨D,m',v'⟩ := int_open l top (less l a').1 (less l b').2
    have mx := (less l a').2
    refine ⟨i,(z _).mpr ⟨mx,D,m',(v' _).mpr ⟨mx,a',b'⟩,?_⟩⟩
    intro y hy iy
    obtain ⟨o,e⟩ := n y iy ((v' _).mp hy).2.1 ((v' _).mp hy).2.2
    exact (w _).mpr ⟨iy,(k _).mpr ⟨(m.2 _ iy).1,d _ (less l o).2 o e⟩⟩
  · rintro ⟨i,m'⟩
    obtain ⟨_,_,_,a',b'⟩ := (z _).mp m'
    exact b' x a' i

theorem close_add (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (k : Closed M L.X t K) (mx : M.mem x L.X)
    (h : ∀ y, M.mem y A ↔ M.mem y K ∨ y = x) : Closed M L.X t A := by
  obtain ⟨U,u',w⟩ := k.2
  obtain ⟨V,v',e⟩ := (singleton_closed l top mx).2
  refine closed_of_local l top (fun y m =>
    ((h _).mp m).elim (k.1 _) fun z => z.symm ▸ mx) ?_
  intro y my no
  have n := (w _).mpr ⟨my,fun z => no ((h _).mpr (.inl z))⟩
  have n' := (e _).mpr ⟨my,fun z =>
    no ((h _).mpr (.inr (((M.laws.pair_spec _ _ _).mp z).elim id id)))⟩
  obtain ⟨W,w',a',b',c'⟩ := both_open l top u' v' n n'
  refine ⟨W,w',a',?_⟩
  intro z mz az
  rcases (h _).mp az with t'|t'
  · exact ((w _).mp (b' _ mz)).2 t'
  · exact ((e _).mp (c' _ mz)).2 ((M.laws.pair_spec _ _ _).mpr (.inl t'))

theorem enlarge (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : M.sub I L.X) (k : Closed M L.X t K) (ki : M.sub K I)
    (m : M.Map f K I) (reg : Regular L K f) (hx : M.mem x I) :
    ∃ A g, Closed M L.X t A ∧ M.sub A I ∧ M.sub K A ∧ M.mem x A ∧
      M.Map g A I ∧ Regular L A g ∧ ∀ y, M.mem y K → M.app g y = M.app f y := by
  by_cases n : M.mem x K
  · exact ⟨K,f,k,ki,fun _ y => y,n,m,reg,fun _ _ => rfl⟩
  obtain ⟨A,h⟩ := M.cut I (push K (M.env x)) (fun t => M.mem (t 0) (t 1) ∨ t 0 = t 2)
    (by int16410)
  have e (y) : M.mem y A ↔ M.mem y K ∨ y = x :=
    (h _).trans ⟨And.right,fun y' => ⟨y'.elim (ki _) (fun z => z.symm ▸ hx),y'⟩⟩
  obtain ⟨R,r'⟩ := M.relate A I (push x (M.env f))
    (fun t => (t 0 = t 2 ∧ t 1 = t 2) ∨ M.atPair (t 3) (t 0) (t 1)) (by int16410)
  change M.Rel A I R (fun a b => (a = x ∧ b = x) ∨ M.atPair f a b) at r'
  obtain ⟨g,mg,read⟩ := select r' fun y hy => by
    rcases (e _).mp hy with z|rfl
    · exact ⟨_,(m.2 _ z).1,.inr (m.2 _ z).2⟩
    · exact ⟨_,hx,.inl ⟨rfl,rfl⟩⟩
  have sub : M.sub K A := fun _ y => (e _).mpr (.inl y)
  have fix (y) (hy : M.mem y K) : M.app g y = M.app f y :=
    (read _ (sub _ hy)).elim (fun u' => (n (u'.1 ▸ hy)).elim) fun u' => (map_at m u').symm
  refine ⟨A,g,close_add l top k (s _ hx) e,fun _ y => ((h _).mp y).1,sub,(e _).mpr (.inr rfl),
    mg,?_,fix⟩
  intro y hy p q p' q'
  rcases (e _).mp hy with a'|rfl
  · rw [fix _ a'] at p' q'
    obtain ⟨a,b,ay,yb,d⟩ := reg y a' _ _ p' q'
    obtain ⟨U,u',w⟩ := int_open l top (less l ay).1 (less l yb).2
    obtain ⟨V,v',z⟩ := (singleton_closed l top (s _ hx)).2
    have my := k.1 _ a'
    have nv := (z _).mpr ⟨my,fun t' =>
      n ((show y = x from ((M.laws.pair_spec _ _ _).mp t').elim id id) ▸ a')⟩
    obtain ⟨W,j',o,m',n'⟩ := both_open l top u' v' ((w _).mpr ⟨my,ay,yb⟩) nv
    obtain ⟨c,d',_,_,cy,yd,t'⟩ := ((top _).mp j').2 _ o
    refine ⟨_,_,cy,yd,?_⟩
    intro i mi ci id'
    have h' := t' _ (less l ci).2 ci id'
    have ii := ((w _).mp (m' _ h')).2
    rcases (e _).mp mi with r'|r'
    · rw [fix _ r']
      exact d _ r' ii.1 ii.2
    · exact (((z _).mp (n' _ h')).2 ((M.laws.pair_spec _ _ _).mpr (.inl r'))).elim
  · obtain ⟨V,v',d⟩ := k.2
    obtain ⟨a,b,_,_,a',b',k'⟩ := ((top _).mp v').2 _ ((d _).mpr ⟨s _ hx,n⟩)
    refine ⟨a,b,a',b',?_⟩
    intro z mz az zb
    rcases (e _).mp mz with r'|rfl
    · exact (((d _).mp (k' _ (less l az).2 az zb)).2 r').elim
    · exact ⟨p',q'⟩

end IU13B.ModelBT.Line.Dyad
