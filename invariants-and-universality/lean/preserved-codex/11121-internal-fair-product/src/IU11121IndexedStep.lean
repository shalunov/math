import IU11121CutClosure
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

/-- Lift the inherited internal recursion theorem to a clocked step
on omega times a ground set, keeping both the graph and the clock inside V. -/
theorem indexed_step (product : V.Product V.omega y u) (m : V.Map p u y) (a0 : V.mem a y) :
    ∃ s, V.Map s V.omega y ∧ V.app s V.empty = a ∧ ∀ n, V.mem n V.omega →
      V.app s (V.succ n) = V.app p (V.ordered n (V.app s n)) := by
  obtain ⟨R,hR⟩ := V.relate u u (push p (push V.omega (V.env y))) (fun z =>
    ∃ n v w k, V.mem n (z 3) ∧ V.mem v (z 4) ∧ z 0 = V.ordered n v ∧
      V.atPair (z 2) (z 0) w ∧ k = V.succ n ∧ z 1 = V.ordered k w) (by sets16410)
  obtain ⟨f,mf,sel⟩ := select hR (by
    intro t ht
    obtain ⟨n,v,hn,hv,e⟩ := (product _).mp ht
    have w := m.2 _ ht
    exact ⟨_,(product _).mpr ⟨_,_,V.laws.infinity.1.2 _ hn,w.1,rfl⟩,n,v,_,_,hn,hv,e,w.2,rfl,rfl⟩)
  have rule (n v) (hn : V.mem n V.omega) (hv : V.mem v y) :
      V.app f (V.ordered n v) = V.ordered (V.succ n) (V.app p (V.ordered n v)) := by
    obtain ⟨i,d,w,k,_,_,e,g,h,l⟩ := sel _ ((product _).mpr ⟨n,v,hn,hv,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (show V.ordered n v = V.ordered i d from e)
    change V.atPair p (V.ordered n v) w at g
    rw [map_at m g,← h]
    exact l
  obtain ⟨t,mt,run⟩ := V.iterate mf ((product _).mpr ⟨_,_,V.laws.infinity.1.1,a0,rfl⟩)
  have init := map_at mt run.1
  have all : ∀ n, V.mem n V.omega → ∃ v, V.mem v y ∧ V.app t n = V.ordered n v := by
    have ind := V.induct (push y (V.env t)) (fun z =>
      ∃ v r, V.mem v (z 1) ∧ V.atPair (z 2) (z 0) r ∧ r = V.ordered (z 0) v)
      (by sets16410)
    have key : ∀ n, V.mem n V.omega → ∃ v r, V.mem v y ∧ V.atPair t n r ∧ r = V.ordered n v := by
      apply ind
      · exact ⟨_,_,a0,run.1,rfl⟩
      intro n hn ih
      obtain ⟨v,r,hv,q,e⟩ := ih
      change V.atPair t n r at q
      change r = V.ordered n v at e
      have eq := V.run_eval mf mt run n hn
      rw [map_at mt q,e,rule _ _ hn hv] at eq
      exact ⟨_,_,(m.2 _ ((product _).mpr ⟨_,_,hn,hv,rfl⟩)).1,(mt.2 _ (V.laws.infinity.1.2 _ hn)).2,eq⟩
    intro n hn
    obtain ⟨v,r,hv,q,e⟩ := key _ hn
    exact ⟨v,hv,(map_at mt q).trans e⟩
  obtain ⟨Q,hQ⟩ := V.relate V.omega y (V.env t) (fun z =>
    ∃ r, V.atPair (z 2) (z 0) r ∧ r = V.ordered (z 0) (z 1)) (by int16410)
  obtain ⟨s,ms,read⟩ := select hQ (by
    intro n hn
    obtain ⟨v,hv,e⟩ := all _ hn
    exact ⟨v,hv,_,(mt.2 _ hn).2,e⟩)
  have link (n) (hn : V.mem n V.omega) : V.app t n = V.ordered n (V.app s n) := by
    obtain ⟨_,q,e⟩ := read n hn
    exact (map_at mt q).trans e
  refine ⟨s,ms,(ordered_inj (M := V) ((link _ V.laws.infinity.1.1).symm.trans init)).2,?_⟩
  intro n hn
  have eq := V.run_eval mf mt run n hn
  rw [link n hn,link _ (V.laws.infinity.1.2 _ hn),rule _ _ hn (ms.2 _ hn).1] at eq
  exact (ordered_inj (M := V) eq).2

end
end IU11121.ProductSpace

