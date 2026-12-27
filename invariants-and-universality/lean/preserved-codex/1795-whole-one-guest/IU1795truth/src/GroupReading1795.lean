import MetricPredicates1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

theorem Scene.unpair (s : Scene M B) (h : pairSet a b ∈ s.V) :
    a ∈ s.V ∧ b ∈ s.V := by
  have u : ({a,b} : S.{u}) ∈ pairSet a b := PSet.mem_pair.mpr (.inr (.refl _))
  have w := s.down h u
  exact ⟨s.down w (PSet.mem_pair.mpr (.inl (.refl _))),
    s.down w (PSet.mem_pair.mpr (.inr (.refl _)))⟩

theorem Scene.edge (s : Scene M B) (h : f ∈ s.V) (t : pairSet a b ∈ f) :
    a ∈ s.V ∧ b ∈ s.V := s.unpair (s.down h t)

theorem Scene.triple (s : Scene M B) (h : f ∈ s.V) (t : pairSet (pairSet a b) c ∈ f) :
    a ∈ s.V ∧ b ∈ s.V ∧ c ∈ s.V :=
  let u := s.edge h t
  ⟨(s.unpair u.1).1,(s.unpair u.1).2,u.2⟩

theorem readSquare (ha : a ∈ s.V) (hb : b ∈ s.V) :
    Here.square s a b ↔ squareSet a b := by
  refine ⟨fun h t => ⟨fun ht => (h t (s.down hb ht)).mp ht,?_⟩,fun h t _ => h t⟩
  rintro ⟨i,hi,j,hj,q⟩
  have y : pairSet i j ∈ s.V := by
    obtain ⟨_,u⟩ := s.rep (s.down ha hi)
    obtain ⟨_,v⟩ := s.rep (s.down ha hj)
    exact s.internal (pairRef u v)
  exact (h t ((PSet.Mem.congr_left q).mpr y)).mpr ⟨_,hi,_,hj,q⟩

theorem readBinary (ha : a ∈ s.V) :
    Here.squareFn s a b f ↔ ∃ p ∈ s.V, squareSet a p ∧ SetFunction p b f := by
  exact exists_congr fun _ => and_congr_right fun h => and_congr (readSquare ha h) Iff.rfl

theorem soundOfGroup (hX : d.X ∈ s.V) (hm : d.mul ∈ s.V) (hr : d.inv ∈ s.V)
    (ho : d.opens ∈ s.V) (ha : d.mode ∈ s.V)
    (h : Here.group s d.X d.e d.mul d.inv d.opens) : d.Sound s.V := by
  obtain ⟨⟨he,bi,un,l,r',inv,assoc⟩,⟨su,top,em,inter,union,haus⟩,cont,iv⟩ := h
  refine ⟨hX,he,hm,hr,ho,ha,(readBinary hX).mp bi,un,l,r',?_,?_,su,top,?_,?_,?_,?_,?_,?_⟩
  · intro x y h
    exact inv _ (s.edge hr h).1 _ (s.edge hr h).2 h
  · intro x y z p q w u v
    obtain ⟨hx,hy,hp⟩ := s.triple hm u
    obtain ⟨_,hz,hq⟩ := s.triple hm v
    have f := assoc _ hx _ hy _ hz _ hp _ hq w
    exact ⟨fun t => (f (s.edge hm t).2 u v).mp t,fun t => (f (s.edge hm t).2 u v).mpr t⟩
  · obtain ⟨u,hu,empty⟩ := em
    exact ⟨_,hu,fun _ j => empty _ (s.down (s.down ho hu) j) j⟩
  · intro p q hp hq
    obtain ⟨u,hu,eq⟩ := inter _ hp _ hq
    exact ⟨_,hu,fun _ => ⟨fun t => (eq _ (s.down (s.down ho hu) t)).mp t,
      fun t => (eq _ (s.down (s.down ho hp) t.1)).mpr t⟩⟩
  · intro p hp sub
    obtain ⟨u,hu,eq⟩ := union _ hp sub
    exact ⟨_,hu,fun _ => ⟨fun t => (eq _ (s.down (s.down ho hu) t)).mp t,
      fun ⟨v,hv,t⟩ => (eq _ (s.down (s.down hp hv) t)).mpr ⟨v,hv,t⟩⟩⟩
  · exact fun {_ _} hx hy => haus _ hx _ hy
  · intro x y z U t hu hz
    obtain ⟨i,j,k⟩ := s.triple hm t
    obtain ⟨p,hp,q,hq,u,v,w⟩ := cont _ i _ j _ k t _ hu hz
    exact ⟨_,hp,_,hq,u,v,fun _ hi _ hj _ a => w _ hi _ hj _ (s.edge hm a).2 a⟩
  intro x y U t hu hy
  obtain ⟨i,j⟩ := s.edge hr t
  obtain ⟨p,hp,u,v⟩ := iv _ i _ j t _ hu hy
  exact ⟨_,hp,u,fun _ hi _ a => v _ hi _ (s.edge hr a).2 a⟩

theorem groupOfSound (h : d.Sound s.V) : Here.group s d.X d.e d.mul d.inv d.opens := by
  refine ⟨⟨h.unit,(readBinary h.carrier).mpr h.binary,h.unary,h.left,h.right,
    fun _ _ _ _ => h.invLaw,fun _ _ _ _ _ _ _ _ _ _ _ _ => h.assoc⟩,
    ⟨h.subsets,h.top,?_,?_,?_,fun _ hx _ hy => h.hausdorff hx hy⟩,?_,?_⟩
  · obtain ⟨u,hu,t⟩ := h.empty
    exact ⟨_,hu,fun _ _ => t _⟩
  · intro _ p _ q
    obtain ⟨_,a,b⟩ := h.inter p q
    exact ⟨_,a,fun _ _ => b _⟩
  · intro _ p q
    obtain ⟨_,a,b⟩ := h.unions _ p q
    exact ⟨_,a,fun _ _ => b _⟩
  · intro _ _ _ _ _ _ t _ hu hz
    obtain ⟨_,hp,_,hq,u,v,w⟩ := h.continuous t hu hz
    exact ⟨_,hp,_,hq,u,v,fun _ hi _ hj _ _ => w _ hi _ hj _⟩
  intro _ _ _ _ t _ hu hy
  obtain ⟨_,hp,u,v⟩ := h.inversion t hu hy
  exact ⟨_,hp,u,fun _ hi _ _ => v _ hi _⟩

end IU1795.Forcing
end
