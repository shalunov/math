import SignedBank1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c O H i x y z w U V σ : ZFSet.{u}} {P : Plain M a b c}
    (C : Comparison P O H)

def Attests (P : InternalForcing M) (T x y p : ZFSet.{u}) :=
  ∃ q ∈ P.carrier, pair p q ∈ P.orderCode ∧ pair (pair x y) q ∈ T

def SignedAt (C : Comparison P O H) (i U V : ZFSet.{u}) :=
  ∀ q d e r, GView C q d e r → ∀ x z, Paint r i x z → z ∈ d ∧
    ∀ y w, Paint r i y w → (z = w → x = y) ∧
      (x ∈ y → (pair z w ∈ e → Attests C.graph U x y (GData q d e r)) ∧
        (pair z w ∉ e → Attests C.graph V x y (GData q d e r)))

variable {G : Set C.graph.Conditions} (g : Generic C.graph G)
    (s : SignedAt C i U V) (k : SignedBank C.graph (prod b b) b σ U V)

include B g s k in
theorem image_preserves (bm : b ∈ M) {p t : C.graph.Conditions}
    (hp : p ∈ G) (ht : t ∈ G) (l : Shows M p.val i x z) (n : Shows M t.val i y w) :
    (z = w → x = y) ∧
      (x ∈ y → (pair x y ∈ val C.graph G σ ↔ pair z w ∈ val C.graph G C.host)) := by
  obtain ⟨u,m,up,ut⟩ := g.directed hp ht
  have left := shows_le B up l
  have right := shows_le B ut n
  obtain ⟨q,d,e,r,j,h⟩ := graph_view C u.property
  rw [j,h.shows_iff B] at left right
  obtain ⟨a,f⟩ := s _ _ _ _ h _ _ left
  obtain ⟨inj,sg⟩ := f _ _ right
  have w' := (s _ _ _ _ h _ _ right).1
  have eq : (⟨_,h.valid⟩ : C.graph.Conditions) = u := Subtype.ext j.symm
  have ue := eq.symm ▸ m
  refine ⟨inj,fun lt => ?_⟩
  have key := pair_mem_prod.mpr ⟨(Paint.typed h.entries left).2.1,(Paint.typed h.entries right).2.1⟩
  have ne : z ≠ w := fun b => mem_irrefl _ ((inj b) ▸ lt)
  rw [h.host_edge B bm g ue a w',and_iff_right ne]
  constructor
  · intro hy
    by_contra no
    obtain ⟨p',t,l,e⟩ := (sg lt).2 no
    exact (k.holds g _ key ⟨_,t⟩ (g.upward ue l)).2 e hy
  intro edge
  obtain ⟨p',t,l,e⟩ := (sg lt).1 edge
  exact (k.holds g _ key ⟨_,t⟩ (g.upward ue l)).1 e


include B g s k in
theorem image_embedding (b' : Square M b) (im : i ∈ M) (a : CoversSources C.graph b i)
    (e : Simple b (val C.graph G σ)) :
    ∃ F ∈ extension C.graph G, Injects b b F ∧
      ∀ x ∈ b, ∀ y ∈ b, ∀ z w, pair x z ∈ F → pair y w ∈ F →
        (pair x y ∈ val C.graph G σ ↔ pair z w ∈ val C.graph G C.host) := by
  obtain ⟨F,m,f,t⟩ := image_selected B C b'.mem im b' a g
  have h := C.middle.2 g
  have step {x y z w} (l : pair x z ∈ F) (r : pair y w ∈ F) :
      (z = w → x = y) ∧
      (x ∈ y → (pair x y ∈ val C.graph G σ ↔ pair z w ∈ val C.graph G C.host)) := by
    obtain ⟨p,hp,u⟩ := t _ _ l
    obtain ⟨q,hq,v⟩ := t _ _ r
    exact image_preserves B C g s k b'.mem hp hq u v
  refine ⟨_,m,⟨f,fun _ _ _ l r => (step l r).1 rfl⟩,?_⟩
  intro x u y v z w l r
  have i := (pair_mem_prod.mp (f.1 l)).2
  have j := (pair_mem_prod.mp (f.1 r)).2
  rcases b'.inf.1.1.2.2 _ u _ v with d|d|d
  · exact (step l r).2 d
  · subst x
    obtain rfl := func_single f l r
    exact iff_of_false (e.2 _ v).1 (h.2 _ i).1
  exact ((e.2 _ u).2 _ v).trans (((step r l).2 d).trans ((h.2 _ j).2 _ i))

include B g in
theorem graph_from_banks (u : StepBound M b c) (h : Chain C.graph b)
    (f : ∀ σ ∈ M, HereditaryName C.graph σ → ∀ U V,
      SignedBank C.graph (prod b b) b σ U V →
      ∃ i ∈ M, SignedAt C i U V ∧ CoversSources C.graph b i) :
    GraphUniversal (extension C.graph G) b (val C.graph G C.host) := by
  refine ⟨(mem_extension C.graph G _).mpr ⟨_,C.middle.1.1,C.middle.1.2.1,rfl⟩,C.middle.2 g,?_⟩
  intro E m e
  obtain ⟨τ,n,y,rfl⟩ := (mem_extension C.graph G _).mp m
  obtain ⟨T,k⟩ := entries_exist B C.graph (B.space.prod u.base.mem u.base.mem) n y
  obtain ⟨U,V,d⟩ := k.signed B u h u.base.bound
  obtain ⟨i,l,s,a⟩ := f _ n y _ _ d
  exact image_embedding B C g s d u.base l a e

end IU1634.Internal
