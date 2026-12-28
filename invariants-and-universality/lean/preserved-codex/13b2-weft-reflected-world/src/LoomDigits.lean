import LoomBits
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

theorem decide_bits (o : LocalOps V U) (c : BitCuts V U)
    (r : FirstTrace.Roster V U X P) (n : V.mem N U) (m : V.mem p P) :
    ∃ a, V.mem a P ∧ V.sub p a ∧ ∀ i, V.mem i V.omega → Settles V P N i a := by
  have b := o.1.1.1.toBasis
  obtain ⟨K,h,y⟩ := r.model.product b.omega r.order
  obtain ⟨f,i,g,d⟩ := choose_turn b c r n h y
  have z := V.laws.infinity.1.1
  obtain ⟨u,l,a,e⟩ := b.iterate h i g ((product_entry y _ _).mpr ⟨z,m⟩)
  obtain ⟨v,t,k⟩ := o.2.2.1.2 _ _ r.order l
  have rng {i x} (l : V.atPair v i x) : V.mem x P := by
    obtain ⟨_,_,_,m,d⟩ := k.1 _ l
    exact (ordered_inj (M := V) d).2.symm ▸ m
  have init (i) (j : V.mem i V.omega) : ∃ x, V.atPair v i x := by
    refine V.induct (V.env v) (fun s => ∃ x, V.atPair (s 1) (s 0) x)
      (by int16410) ⟨_,(k.2 _ _ z m).mpr ⟨_,e.1,rfl⟩⟩ ?_ i j
    rintro x e₀ ⟨p,b⟩
    obtain ⟨w,w₀,w₁⟩ := (k.2 _ _ e₀ (rng b)).mp b
    obtain ⟨_,_,_,q,h₁,h₂,rfl,_⟩ := d _ (a.2 _ e₀).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (((map_at a w₀).trans w₁).symm.trans h₁)
    have eq := (V.run_eval g a e _ e₀).trans h₂
    have s := V.laws.infinity.1.2 _ e₀
    have u₀ := (a.2 _ s).1
    rw [eq] at u₀
    exact ⟨q,(k.2 _ _ s ((product_entry y _ _).mp u₀).2).mpr ⟨_,(a.2 _ s).2,eq⟩⟩
  obtain ⟨mv,bv⟩ := k.map (by
    intro j e
    obtain ⟨x,w⟩ := init _ e
    have p := (rng w)
    obtain ⟨_,m,rfl⟩ := (k.2 _ _ e p).mp w
    refine ⟨x,p,⟨_,m,rfl⟩,?_⟩
    rintro z _ ⟨_,z₀,rfl⟩
    exact (ordered_inj (M := V) ((map_at a z₀).symm.trans (map_at a m))).2)
  have eq (j) (w : V.mem j V.omega) : V.app u j = V.ordered j (V.app v j) := by
    obtain ⟨_,p,q⟩ := bv _ w
    exact (map_at a p).trans q
  have next (j) (w : V.mem j V.omega) :
      V.sub (V.app v j) (V.app v (V.succ j)) ∧ Settles V P N j (V.app v (V.succ j)) := by
    obtain ⟨_,_,_,q,z₀,z₁,rfl,p,d⟩ := d _ (a.2 _ w).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((eq _ w).symm.trans z₀)
    rw [(ordered_inj (M := V) ((eq _ (V.laws.infinity.1.2 _ w)).symm.trans
      ((V.run_eval g a e _ w).trans z₁))).2]
    exact ⟨p,d⟩
  obtain ⟨q,qn,j⟩ := little_union o.2.2.2.1 r t mv (fun _ w => (next _ w).1)
  refine ⟨_,qn,(ordered_inj (M := V) ((eq _ z).symm.trans (map_at a e.1))).2 ▸ j _ z,?_⟩
  intro i w
  have u := j _ (V.laws.infinity.1.2 _ w)
  rcases (next _ w).2 with ⟨_,l,k,h⟩|r
  · exact .inl ⟨_,l,k,down h u⟩
  exact .inr (fun _ h t => (r _ h t).lower_left u)

end IU13B2.Dyadic.InternalTree.Loom
