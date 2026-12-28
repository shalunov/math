import LoomTicks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

theorem pin_sequence (o : Basis V U) (c : TickOps V U) (r : FirstTrace.Roster V U X P)
    (q₀ : Portion V U W.Q Q) (q : V.mem Q U) (n : V.mem N U) (l : V.mem w U)
    (hw : V.Map w V.omega S) (hp : V.mem p P) :
    ∃ f, V.mem f U ∧ V.Map f V.omega P ∧ V.app f V.empty = p ∧ ∀ i, V.mem i V.omega →
      V.sub (V.app f i) (V.app f (V.succ i)) ∧ Pin V P Q N (V.app w i) (V.app f (V.succ i)) := by
  obtain ⟨K,t,k₀⟩ := r.model.product o.omega r.order
  obtain ⟨u,j,m,b⟩ := tick_rule o c r q₀ q n l hw t k₀
  have z := V.laws.infinity.1.1
  obtain ⟨v,a,g,d⟩ := o.iterate t j m ((product_entry k₀ _ _).mpr ⟨z,hp⟩)
  have step (i x) (e : V.mem i V.omega) (h : V.app v i = V.ordered i x) :
      ∃ y, V.app v (V.succ i) = V.ordered (V.succ i) y ∧ V.sub x y ∧ Pin V P Q N (V.app w i) y := by
    obtain ⟨i',_,p',y,_,f,w',rfl,eq,k,act⟩ := b _ (g.2 _ e).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (h.symm.trans f)
    rw [map_at hw w']
    exact ⟨_,(V.run_eval m g d _ e).trans eq,k,act⟩
  have rows : ∀ i, V.mem i V.omega → ∃ y b, V.atPair v i b ∧ b = V.ordered i y := by
    refine V.induct (V.env v)
      (fun s => ∃ y b, V.atPair (s 1) (s 0) b ∧ b = V.ordered (s 0) y)
      (by int16410) ⟨p,_,d.1,rfl⟩ ?_
    rintro i e ⟨y,b,p',w'⟩
    obtain ⟨x,h,_⟩ := step _ _ e ((map_at g p').trans w')
    exact ⟨_,_,(g.2 _ (V.laws.infinity.1.2 _ e)).2,h⟩
  obtain ⟨R,y,h⟩ := c.2 _ _ r.order a
  obtain ⟨f,read⟩ := h.map (by
    intro i e
    obtain ⟨x,_,r₀,rfl⟩ := rows i e
    refine ⟨x,((product_entry k₀ _ _).mp (pair_domain g r₀).2).2,⟨_,r₀,rfl⟩,?_⟩
    rintro u _ ⟨_,r₁,rfl⟩
    exact (ordered_inj (M := V) ((map_at g r₁).symm.trans (map_at g r₀))).2)
  have coord (i) (e : V.mem i V.omega) : V.app v i = V.ordered i (V.app R i) := by
    obtain ⟨_,m,h⟩ := read i e
    exact (map_at g m).trans h
  refine ⟨R,y,f,(ordered_inj (M := V) ((coord _ z).symm.trans (map_at g d.1))).2,?_⟩
  intro i e
  obtain ⟨_,m,y,h⟩ := step _ _ e (coord _ e)
  rw [(ordered_inj (M := V) ((coord _ (V.laws.infinity.1.2 _ e)).symm.trans m)).2]
  exact ⟨y,h⟩

theorem pin_all (o : Basis V U) (c : TickOps V U) (u : UnionOps V U) (k : CountOps V U)
    (r : FirstTrace.Roster V U X P) (q₀ : Portion V U W.Q Q) (q : V.mem Q U)
    (n : V.mem N U) (s : SmallIn V U S) (hp : V.mem p P) :
    ∃ a, V.mem a P ∧ V.sub p a ∧ ∀ i, V.mem i S → Pin V P Q N i a := by
  by_cases d : ∃ i, V.mem i S
  · obtain ⟨w,h,t,f⟩ := k.2.2.2.2 _ s d
    obtain ⟨l,y,g,m,z⟩ := pin_sequence o c r q₀ q n h t hp
    obtain ⟨a,b,j⟩ := little_union u r y g (fun _ i => (z _ i).1)
    refine ⟨_,b,m ▸ j _ V.laws.infinity.1.1,?_⟩
    intro i e
    obtain ⟨x,v,rfl⟩ := f _ e
    exact pin_up (z _ v).2 (j _ (V.laws.infinity.1.2 _ v))
  exact ⟨_,hp,fun _ e => e,fun i e => (d ⟨i,e⟩).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
