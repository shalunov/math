import CondChart
namespace IU872.ZF.ZFAD
universe u
open Ops.Model
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 9000000
variable {F W L P T U : V}

theorem cc_spill (T U m a : V)
    (all : ∀ b, E b z.ops.N → z.model.TapeFull (CNoCross z.ops T U m a b)) :
    z.model.TapeFull (fun x => ∀ b, E b z.ops.N → CNoCross z.ops T U m a b x) := by
  intro k hk
  let p := fun b O => ∀ x, E x z.model.tape → ¬ E x O → CNoCross z.ops T U m a b x
  obtain ⟨D,c,d⟩ := z.prefix_spill hk p (by unfold p CNoCross;zf_form) (by
    intro b l hb sum
    obtain ⟨_,hl,_,u⟩ := z.model.add_total hk hb
    obtain rfl := u _ sum
    exact all b hb _ (z.model.ind.2 _ hl))
  refine ⟨D,c,?_⟩
  intro x hx nd b hb
  obtain ⟨O,od,e⟩ := d _ hb
  exact e _ hx (fun v => nd (od _ v))

theorem cc_spill_pair (T U m : V)
    (all : ∀ a b, E a z.ops.N → E b z.ops.N → z.model.TapeFull (CNoCross z.ops T U m a b)) :
    z.model.TapeFull (fun x => ∀ a b, E a z.ops.N → E b z.ops.N → CNoCross z.ops T U m a b x) := by
  intro k hk
  let p := fun a O => ∀ x, E x z.model.tape → ¬ E x O →
    ∀ b, E b z.ops.N → CNoCross z.ops T U m a b x
  obtain ⟨D,c,d⟩ := z.prefix_spill hk p (by unfold p CNoCross;zf_form) (by
    intro a l ha sum
    obtain ⟨_,hl,_,u⟩ := z.model.add_total hk ha
    obtain rfl := u _ sum
    exact z.cc_spill T U m a (fun b hb => all a b ha hb) _ (z.model.ind.2 _ hl))
  refine ⟨D,c,?_⟩
  intro x hx nd a b ha hb
  obtain ⟨O,od,e⟩ := d _ ha
  exact e _ hx (fun v => nd (od _ v)) b hb

theorem cc_spill_all (T U : V)
    (all : ∀ m a b, E m z.ops.N → E a z.ops.N → E b z.ops.N →
      z.model.TapeFull (CNoCross z.ops T U m a b)) :
    z.model.TapeFull (fun x => ∀ m a b, E m z.ops.N → E a z.ops.N → E b z.ops.N →
      CNoCross z.ops T U m a b x) := by
  intro k hk
  let p := fun m O => ∀ x, E x z.model.tape → ¬ E x O →
    ∀ a b, E a z.ops.N → E b z.ops.N → CNoCross z.ops T U m a b x
  obtain ⟨D,c,d⟩ := z.prefix_spill hk p (by unfold p CNoCross;zf_form) (by
    intro m l hm sum
    obtain ⟨_,hl,_,u⟩ := z.model.add_total hk hm
    obtain rfl := u _ sum
    exact z.cc_spill_pair T U m (fun a b ha hb => all m a b hm ha hb) _ (z.model.ind.2 _ hl))
  refine ⟨D,c,?_⟩
  intro x hx nd m a b hm ha hb
  obtain ⟨O,od,e⟩ := d _ hm
  exact e _ hx (fun v => nd (od _ v)) a b ha hb

theorem cc_full_set (f : z.model.TapeLusin W F)
    (e : ∀ m x, E m z.ops.N → E x W → (z.ops.App P m x ↔ ¬ z.ops.App L m x))
    (t : z.model.CChart F W L T) (u : z.model.CChart F W P U) :
    ∃ K, z.ops.Sub K W ∧ z.model.TapeFull (fun x => E x K) ∧
      ∀ x m a b, E x K → E m z.ops.N → E a z.ops.N → E b z.ops.N →
        CNoCross z.ops T U m a b x := by
  let p := fun x => ∀ m a b, E m z.ops.N → E a z.ops.N → E b z.ops.N → CNoCross z.ops T U m a b x
  obtain ⟨K,k⟩ := z.model.sep W p (by unfold p CNoCross;zf_form)
  have all := z.cc_spill_all T U (fun _ a b hm ha hb =>
    z.model.cc_one_gap z.comparison_ready f e t u hm ⟨a,ha⟩ ⟨b,hb⟩)
  refine ⟨K,(fun _ v => ((k _).mp v).1),?_,fun x _ _ _ v => ((k _).mp v).2 _ _ _⟩
  intro j hj
  obtain ⟨O,co,out⟩ := all _ (z.model.ind.2 _ hj)
  obtain ⟨Q,cq,w,_⟩ := f.pieces _ (z.model.ind.2 _ hj)
  obtain ⟨D,c,od,qd⟩ := z.model.cap_pair hj co cq
  exact ⟨D,c,fun x hx nd => (k x).mpr ⟨w _ hx (fun v => nd (qd _ v)),
    out _ hx (fun v => nd (od _ v))⟩⟩
end IU872.ZF.ZFAD
