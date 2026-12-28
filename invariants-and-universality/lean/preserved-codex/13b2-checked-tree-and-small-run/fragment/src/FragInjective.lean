import FragTotal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

theorem Graph.maps (g : Graph V A A T f) : V.Map f A T ∧ V.Onto f A T := by
  obtain ⟨m,h⟩ := g.rel.map (by
    intro x a
    obtain ⟨_,y,w⟩ := (g.good _).mp a
    exact ⟨_,(g.range _).mpr ⟨_,a,w⟩,w,fun _ _ l => unique a l w⟩)
  refine ⟨m,?_⟩
  intro y b
  obtain ⟨x,a,r⟩ := (g.range _).mp b
  exact ⟨_,a,unique a (h _ a) r⟩

theorem Graph.image (g : Graph V A A T f) (a : V.mem x A) :
    V.mem y (V.app f x) ↔ ∃ i, V.mem i A ∧ V.mem i x ∧ V.app f i = y := by
  have m := g.maps.1
  refine ((g.piece _ _ a (m.2 _ a).2).2 y).trans (exists_congr fun i =>
    and_congr_right fun b => and_congr_right fun _ => ?_)
  exact ⟨map_at m,fun e => e ▸ (m.2 _ b).2⟩

theorem Graph.injective (g : Graph V A A T f) (h : Ext V A) : ∀ i j, V.mem i A → V.mem j A → V.app f i = V.app f j → i = j := by
  obtain ⟨B,t⟩ := V.cut A (push A (V.env f))
    (fun s => ∃ y z, V.mem y (s 1) ∧ V.atPair (s 2) (s 0) z ∧ V.atPair (s 2) y z ∧ s 0 ≠ y)
    (by int16410)
  have m := g.maps.1
  have bad (i j) (p : V.mem i A) (q : V.mem j A) (e : V.app f i = V.app f j) (n : i ≠ j) :
      V.mem i B := (t _).mpr ⟨p,j,_,q,(m.2 _ p).2,e.symm ▸ (m.2 _ q).2,n⟩
  intro x y a b e
  by_contra n
  obtain ⟨i,s,d⟩ := V.laws.foundation _ (nonempty_set (bad x y a b e n))
  obtain ⟨u,j,z,v,w,r,k⟩ := (t i).mp s
  have eq : V.app f i = V.app f j := (map_at m w).trans (map_at m r).symm
  apply k
  apply h _ _ u v
  intro l hl
  constructor
  · intro p
    obtain ⟨o,ho,b',c⟩ := (g.image v).mp
      (eq ▸ (g.image u).mpr ⟨l,hl,p,rfl⟩ : V.mem (V.app f l) (V.app f j))
    have k' : l = o := Classical.byContradiction fun a => d _ p (bad _ _ hl ho c.symm a)
    exact k'.symm ▸ b'
  intro p
  obtain ⟨o,ho,b',c⟩ := (g.image u).mp
    (eq.symm ▸ (g.image v).mpr ⟨l,hl,p,rfl⟩ : V.mem (V.app f l) (V.app f i))
  have k' : o = l := Classical.byContradiction fun a => d _ b' (bad _ _ ho hl c a)
  exact k' ▸ b'

end IU13B2.Dyadic.Fragment
