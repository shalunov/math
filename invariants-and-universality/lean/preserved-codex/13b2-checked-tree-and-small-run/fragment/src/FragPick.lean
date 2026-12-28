import FragSat
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open IU11121.Hull

def Enough (V : ZFCModel.{0}) (H : V.obj) (P : V.obj → Prop) :=
  ∃ f, Rule V H f ∧ ∀ A, V.sub A H → Closed V H f A → P A

variable {P Q : V.obj → Prop}

theorem Enough.base (h : ∀ A, V.sub A H → P A) : Enough V H P := by
  refine ⟨V.empty,?_,fun A s _ => h A s⟩
  intro x y _ _ S s
  refine sub_bound ?_
  exact fun _ m => (V.laws.empty_spec _ ((s _).mp m).2).elim

theorem Enough.both (p : Enough V H P) (q : Enough V H Q) :
    Enough V H (fun A => P A ∧ Q A) := by
  obtain ⟨f,h,b⟩ := p
  obtain ⟨g,k,d⟩ := q
  exact ⟨_,h.add k,fun A s c => ⟨b A s c.parts.1,d A s c.parts.2⟩⟩

theorem Enough.apply (p : Enough V H P) (h : ∀ A, V.sub A H → P A → Q A) :
    Enough V H Q := by
  obtain ⟨f,k,b⟩ := p
  exact ⟨f,k,fun A s c => h A s (b A s c)⟩

theorem pick {R : V.obj → V.obj → Prop} (t : V.Product H H T) (r : V.Rel T H f R)
    (tot : ∀ x y, V.mem x H → V.mem y H → ∃ z, V.mem z H ∧ R (V.ordered x y) z) :
    Enough V H (fun A => ∀ x y, V.mem x A → V.mem y A →
      ∃ z, V.mem z A ∧ R (V.ordered x y) z) := by
  obtain ⟨g,m,k⟩ := select r (by
    intro i hi
    obtain ⟨x,y,hx,hy,rfl⟩ := (t _).mp hi
    exact tot x y hx hy)
  refine ⟨g,?_,?_⟩
  · intro x y _ _ S s
    refine ZFCModel.trans (sub_bound ?_) (Cross.single_count V (V.app g (V.ordered x y)))
    exact fun z hz => (V.laws.pair_spec _ _ _).mpr (.inl (map_at m ((s _).mp hz).2).symm)
  intro A sub c x y hx hy
  have b := (t _).mpr ⟨_,_,sub _ hx,sub _ hy,rfl⟩
  exact ⟨_,c.2 _ _ _ hx hy (m.2 _ b).1 (m.2 _ b).2,k _ b⟩

theorem tuples (h : Universe V k χ H) : Enough V H (Tuples V) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨f,r⟩ := V.relate T H (V.env H) (fun s => s 0 = s 1) (by int16410)
  apply (pick t r (fun _ _ a b => ⟨_,h.ordered a b,rfl⟩)).apply
  intro A _ w x y a b
  obtain ⟨z,m,e⟩ := w x y a b
  change V.ordered x y = z at e
  exact e.symm ▸ m

end IU13B2.Dyadic.Fragment
