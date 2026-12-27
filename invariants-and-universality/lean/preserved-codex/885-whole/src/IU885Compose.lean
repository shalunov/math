import IU885Projection
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {D X Y Z A B p q r F G H W V : M}

def Chain (F G H : M) := ∀ x y z, edge F x y → edge G y z → edge H x z

theorem chain (f : MapOn F X Y) (g : MapOn G Y Z) :
    ∃ H, MapOn H X Z ∧ Chain F G H := by
  obtain ⟨H,t,v⟩ := graph_of (a:=X) (b:=Z) (fun x z => ∃ y, edge F x y ∧ edge G y z)
    (by iu884_formula)
    (by
      intro x k
      obtain ⟨y,e⟩ := f.2.1 _ k
      obtain ⟨z,w⟩ := g.2.1 _ (f.val e).2
      exact ⟨z,(g.val w).2,y,e,w⟩)
    (by
      rintro _ _ _ _ ⟨y,e,k⟩ ⟨y',r,t⟩
      obtain rfl := f.2.2 _ _ _ e r
      exact g.2.2 _ _ _ k t)
  exact ⟨H,t,fun x y _ e w => (v _ _).mpr ⟨(f.val e).1,y,e,w⟩⟩

theorem Chain.borel (h : Chain F G H) (f : BorelMap F) (g : BorelMap G)
    (m : MapOn H (power ωₘ) (power ωₘ)) : BorelMap H := by
  refine ⟨m,fun A B a b => ?_⟩
  obtain ⟨C,c⟩ := back G A
  apply f.2 _ _ (g.2 _ _ a c)
  intro x
  by_cases t : x ∈ₘ power ωₘ
  · obtain ⟨y,e⟩ := f.1.2.1 _ t
    obtain ⟨z,w⟩ := g.1.2.1 _ (f.1.val e).2
    have v := (pre_iff m b (h _ _ _ e w)).trans (pre_iff g.1 c w).symm
    refine v.trans ⟨fun l => ⟨t,y,e,l⟩,?_⟩
    rintro ⟨_,y',e',l⟩
    exact f.1.2.2 _ _ _ e' e ▸ l
  exact iff_of_false (fun l => t ((b _).mp l).1) (fun l => t l.1)

theorem Chain.liftable (h : Chain F G H) (m : MapOn q (power ωₘ) Y)
    (a : Liftable p q F) (b : Liftable q r G) : Liftable p r H := by
  obtain ⟨U,u,i⟩ := a
  obtain ⟨V,v,j⟩ := b
  obtain ⟨T,t,w⟩ := chain u.1 v.1
  refine ⟨T,w.borel u v t,fun x z c d e g k => ?_⟩
  obtain ⟨y,l⟩ := u.1.2.1 _ (t.val g).1
  obtain ⟨z',o⟩ := v.1.2.1 _ (u.1.val l).2
  obtain rfl := t.2.2 _ _ _ g (w _ _ _ l o)
  obtain ⟨a,f⟩ := m.2.1 _ (u.1.val l).2
  exact h _ _ _ (i _ _ _ _ e l f) (j _ _ _ _ f o k)

theorem Chain.martin (h : Chain F G H) (f : MapOn F D Y)
    (t : MapOn H D Z) (u : MartinImage F Y W) (j : ImageOf Y W Z V G) :
    MartinImage H Z V := by
  intro A a
  obtain ⟨B,b⟩ := pull Y G A
  rw [j.2 _ _ a b,u _ (fun _ k => ((b _).mp k).1)]
  constructor
  · rintro ⟨c,e,r⟩
    refine ⟨c,e,fun x d z hx l v k => ?_⟩
    obtain ⟨y,w⟩ := f.2.1 _ (t.val k).1
    obtain ⟨z',m⟩ := j.1.2.1 _ (f.val w).2
    obtain rfl := t.2.2 _ _ _ k (h _ _ _ w m)
    exact (pull_iff j.1 b m).mp (r x d _ hx l v w)
  rintro ⟨c,e,r⟩
  refine ⟨c,e,fun x d y hx l v k => ?_⟩
  obtain ⟨z,m⟩ := j.1.2.1 _ (f.val k).2
  exact (pull_iff j.1 b m).mpr (r x d _ hx l v (h _ _ _ k m))
