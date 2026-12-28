import NativeFields1634

/-! Countable closure on the actual first preparation in the ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

variable {V : ZFCModel.{0}} {P : Poset V}
  {A X p k i : V.obj}

def Descending (P : Poset V) (A : V.obj) :=
  ∀ p q, V.mem p A → V.mem q A → Refines P p q ∨ Refines P q p

def Closed (P : Poset V) :=
  ∀ p, P.valid p → ∀ A, V.AtMost A V.omega → (∀ q, V.mem q A → Refines P q p) →
    Descending P A → ∃ r, Refines P r p ∧ ∀ q, V.mem q A → Refines P r q

theorem count_union_bound (inf : V.InfiniteCard k) (bd : V.AtMost A k)
    (sz : ∀ p, V.mem p A → V.AtMost p k) : V.AtMost (V.sUnion A) k := by
  obtain ⟨r,w⟩ := V.defineRel A (V.sUnion A) (fun p t => V.mem t p) (by slots1634)
  apply cover_bound (r:=r) inf bd
  · intro x hx
    obtain ⟨p,hp,h⟩ := (V.laws.union_spec A _).mp hx
    exact ⟨_,hp,(w.2 _ _ hp hx).mpr h⟩
  intro p hp S eq
  apply IU16410.ZFCModel.trans _ (sz _ hp)
  apply sub_bound
  intro t ht
  obtain ⟨h,g⟩ := (eq _).mp ht
  exact (w.2 _ _ hp h).mp g

theorem count_small (m : small V V.omegaOne i) : V.AtMost i V.omega := by
  obtain ⟨a,h,b⟩ := m
  exact IU16410.ZFCModel.trans b (below_one h)

theorem add_closed (V : ZFCModel.{0}) (X : V.obj) : Closed (add V X V.omegaOne) := by
  intro p hp A sz s chain
  by_cases has : ∃ q, V.mem q A
  swap
  · exact ⟨p,self hp,fun q h => (has ⟨q,h⟩).elim⟩
  obtain ⟨q,hq⟩ := has
  let r := V.sUnion A
  have sub {u} (hu : V.mem u A) : V.sub u r :=
    fun _ h => (V.laws.union_spec _ _).mpr ⟨_,hu,h⟩
  have size : V.AtMost r V.omega := by
    apply count_union_bound ⟨V.omega_card,.inl rfl⟩ sz
    intro u hu
    obtain ⟨d,_,l,m⟩ := (s _ hu).1
    exact IU16410.ZFCModel.trans (graph_size m) (count_small l)
  suffices valid : (add V X V.omegaOne).valid r by
    exact ⟨r,⟨valid,hp,fun _ ht => sub hq _ ((s q hq).2.2 _ ht)⟩,fun u hu =>
      ⟨valid,(s _ hu).1,sub hu⟩⟩
  have graph (t) (ht : V.mem t r) : ∃ x y, V.mem x X ∧ V.mem y V.two ∧ t = V.ordered x y := by
    obtain ⟨u,hu,h⟩ := (V.laws.union_spec _ _).mp ht
    obtain ⟨d,b,_,m⟩ := (s _ hu).1
    obtain ⟨x,hx,e⟩ := m.1 _ h
    exact ⟨x,_,b _ hx,(m.2 _ hx).1,e⟩
  have get {x y} (z : V.atPair r x y) : V.app r x = y := by
    apply V.laws.application r x y z
    intro w k
    obtain ⟨u,hu,h⟩ := (V.laws.union_spec _ _).mp z
    obtain ⟨v,hv,b⟩ := (V.laws.union_spec _ _).mp k
    rcases chain _ _ hu hv with h₁|h₂
    · obtain ⟨d,_,_,m⟩ := h₁.1
      exact (map_at m (h₁.2.2 _ b)).symm.trans (map_at m h)
    · obtain ⟨d,_,_,m⟩ := h₂.1
      exact (map_at m b).symm.trans (map_at m (h₂.2.2 _ h))
  obtain ⟨D,e,n⟩ := image_sub (fieldDF V false) r X (by
    intro t ht
    obtain ⟨xx,yy,u,_,rfl⟩ := graph t ht
    change V.mem (π₀ V (V.ordered xx yy)) X; rwa [π₀_pair])
  refine ⟨D,?_,⟨_,V.laws.omegaOne_spec.2.1,IU16410.ZFCModel.trans n size⟩,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := (e _).mp hx
    obtain ⟨xx,yy,u,_,rfl⟩ := graph t ht
    change V.mem (π₀ V (V.ordered xx yy)) X; rwa [π₀_pair]
  · intro t ht
    obtain ⟨x,y,_,_,rfl⟩ := graph t ht
    exact ⟨x,(e _).mpr ⟨_,ht,π₀_pair V _ _⟩,congrArg (V.ordered x) (get ht).symm⟩
  · intro x hx
    obtain ⟨t,ht,f⟩ := (e _).mp hx
    obtain ⟨x,y,_,hy,rfl⟩ := graph t ht
    rw [← f,show field V false (V.ordered x y) = x from π₀_pair _ _ _, get ht]
    exact ⟨hy,ht⟩

end IU1634.Native
