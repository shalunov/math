import IU13BTailThrough

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))


include g
theorem join (o : V.Ordinal d) (i : V.mem a d) (t : Cut V P d J)
    (l : V.mem p J) (u : Bank13B2.Prefix V p (V.succ a) q) (w : V.mem r R)
    (v : Viable V P a (segment V G Q) r) (e : V.atPair L r q) :
    ∃ x, Viable V J a (segment V G Q) x ∧ V.atPair L x p ∧ V.atPair L x r := by
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun z => z.symm ▸ i)
  have c : Cut V J a Q := fun x => ⟨fun z =>
    ⟨cut_inside s₀.left t (o.1 _ i) _ z,((s₀.left _).mp z).2⟩,fun z =>
      (s₀.left _).mpr ⟨((t _).mp z.1).1,z.2⟩⟩
  have f : Cut V R a Q := fun x => ⟨fun z =>
    ⟨cut_inside s₀.left s₀.right (fun _ j => (V.mem_succ _ _).mpr (.inl j)) _ z,
      ((s₀.left _).mp z).2⟩,fun z => (s₀.left _).mpr ⟨((s₀.right _).mp z.1).1,z.2⟩⟩
  obtain ⟨B,b⟩ := V.cut J (push L (push p (V.env r)))
    (fun s => V.atPair (s 1) (s 0) (s 2) ∧ V.atPair (s 1) (s 0) (s 3)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x J ∧ V.atPair L x p ∧ V.atPair L x r at b
  let oj := cut_order s₀.it.orderOn t
  let oo := cut_order s₀.it.orderOn s₀.right
  have od := ord_mem V.laws.omegaTwo_spec.1.1 s₀.next
  have pr := cut_projection s₀.it o t
  obtain ⟨q₀,_,_,combine⟩ := pr.restrict _ s₀.next _ _ l u
  have j (x) (hx : x ∈ segment V G Q) : ∃ y, V.mem y B ∧ V.atPair L y x := by
    obtain ⟨z,m,k,d⟩ := amalgamate oo (cut_projection s₀.it od s₀.right) s₀.here f
      (s₀.before g) r ⟨w,v.2⟩ x hx
    have z₀ := cut_inside s₀.right t sub _ m
    have l₀ := oj.transitive _ _ _ z₀ (cut_inside s₀.right t sub _ w) q₀ k e
    obtain ⟨y,y₀,y₁,y₂⟩ := combine z z₀ ((s₀.right _).mp m).2 l₀
    exact ⟨y,(b _).mpr ⟨y₀,y₁,oj.transitive _ _ _ y₀ z₀ (cut_inside s₀.right t sub _ w) y₂ k⟩,
      oj.transitive _ _ _ y₀ z₀ ((c _).mp hx.2).1 y₂ d⟩
  obtain ⟨x,z,hx⟩ := meet_below oj pr s₀.here c (s₀.before g) (fun _ l => ((b _).mp l).1) j
  exact ⟨x,z,((b _).mp hx).2⟩

end IU13B1.Tail
