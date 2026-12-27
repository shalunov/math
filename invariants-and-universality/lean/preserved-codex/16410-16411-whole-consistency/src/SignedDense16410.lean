import PullCuts16410
import DenseSubgroup16411

/-! Actual dense signed diagrams on a given internally infinite cardinal.
The non-injective generator enumeration is intentional. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster IU16411
variable {M : ZFCModel.{0}} {G : GroupCode M} {k t d S : M.obj}

theorem dense_by_weight (D : GroupTopology G t) (w : WeightLE G t k) :
    ∃ F, IndexedDense G t k F := by
  obtain ⟨R,H⟩ := w
  obtain ⟨r,P⟩ := M.relate k G.carrier (push R (M.env G.carrier))
    (fun s => ∀ z, M.mem z (s 3) → M.atPair (s 2) z (s 0) → M.atPair (s 2) (s 1) (s 0))
    (by sets16410)
  change M.Rel k G.carrier r (fun i x => ∀ z, M.mem z G.carrier → M.atPair R z i → M.atPair R x i) at P
  obtain ⟨F,m,hit⟩ := select P (fun i _ => by
    by_cases he : ∃ z, M.mem z G.carrier ∧ M.atPair R z i
    · obtain ⟨z,hz,b⟩ := he
      exact ⟨z,hz,fun _ _ _ => b⟩
    exact ⟨_,G.unit_mem,fun z hz b => (he ⟨z,hz,b⟩).elim⟩)
  refine ⟨F,m,?_⟩
  intro U x hu hx
  have c := D.subsets _ hu _ hx
  obtain ⟨i,V,hi,_,v,s,p⟩ := H _ hu _ c hx
  exact ⟨i,hi,s _ ((p _).mpr (hit i hi _ c ((p _).mp v)))⟩

theorem hull_labels (h : DenseHull.HullSet G t S) (b : M.AtMost S k) :
    ∃ α, M.Map α k G.carrier ∧ M.Map α k S ∧ M.Onto α k S := by
  obtain ⟨j,J,inj⟩ := b
  obtain ⟨r,R⟩ := M.relate k S (M.env j) (fun s => ∀ x, M.atPair (s 2) x (s 0) → s 1 = x)
    (by sets16410)
  change M.Rel k S r (fun i y => ∀ x, M.atPair j x i → y = x) at R
  obtain ⟨α,F,hit⟩ := select R (fun i _ => by
    by_cases he : ∃ x, M.atPair j x i
    · obtain ⟨x,hx⟩ := he
      have m := (pair_domain J hx).1
      exact ⟨x,m,fun z hz => inj _ _ m (pair_domain J hz).1 ((map_at J hx).trans (map_at J hz).symm)⟩
    exact ⟨G.id,h.unit,fun x hx => (he ⟨x,hx⟩).elim⟩)
  refine ⟨α,⟨F.1,fun x hx => ⟨h.subset _ (F.2 _ hx).1,(F.2 _ hx).2⟩⟩,F,?_⟩
  exact fun x hx => ⟨_,(J.2 _ hx).1,hit _ (J.2 _ hx).1 x (J.2 _ hx).2⟩

theorem signed_hull_projection (T : SignedGroupChart M k) (h : DenseHull.HullSet G t S)
    (b : M.AtMost S k) :
    ∃ E, Hom T.group G E ∧ M.Map E T.group.carrier S ∧ M.Onto E T.group.carrier S := by
  obtain ⟨α,F,FS,onto⟩ := hull_labels h b
  obtain ⟨f,L,pos,inv⟩ := signed_assignment (G := G) T F
  obtain ⟨E,P⟩ := word_evaluator (G := G) T L
  have inside (a) (ha : M.mem a T.letters) : M.mem (M.app f a) S := by
    obtain ⟨i,t,hi,ht,rfl⟩ := (T.signed.letters _).mp ha
    have hiS := (FS.2 _ hi).1
    rcases two_signs ht with rfl|rfl
    · rw [pos _ hi]
      exact hiS
    have z : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
    have p : M.mem (M.ordered i M.empty) T.letters := (T.signed.letters _).mpr ⟨_,_,hi,z,rfl⟩
    have c := inv _ p
    rw [T.signed.negZero i hi,pos _ hi] at c
    have u := (F.2 _ hi).1
    have r := word_cancel_left G u (L.2 _ ha).1
    rw [c] at r
    have e : M.app f (M.ordered i M.one) = G.inverse (M.app α i) :=
      r.symm.trans (G.unit_law _ (inverse_mem G u)).2
    rw [e]
    exact h.inverse G hiS
  obtain ⟨X,R⟩ := M.cut T.group.carrier (push E (M.env S))
    (fun s => ∃ x, M.atPair (s 1) (s 0) x ∧ M.mem x (s 2)) (by sets16410)
  have read (x) (hx : M.mem x T.group.carrier) : M.mem x X ↔ M.mem (M.app E x) S := by
    rw [R]
    constructor
    · rintro ⟨_,y,p,hy⟩
      change M.atPair E x y at p
      rw [map_at P.graph p]
      exact hy
    exact fun hy => ⟨hx,_,(P.graph.2 _ hx).2,hy⟩
  have unit := (read _ T.group.unit_mem).mpr (P.empty.symm ▸ h.unit)
  have all : M.sub T.group.carrier X := by
    refine signed_closure T unit ?_
    intro x a l hx ih ha W tip
    have endpt := product_mem T.group hx (letter_code T W)
    apply (read _ endpt).mpr
    rw [P.step inv hx endpt (product_single_step T.word_iff T.product hx W tip)]
    exact h.product G ((read _ hx).mp ih) (inside _ ha)
  refine ⟨E,P.hom inv,⟨P.graph.1,fun x hx =>
    ⟨(read _ hx).mp (all _ hx),(P.graph.2 _ hx).2⟩⟩,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := onto x hx
  have z : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  have p : M.mem (M.ordered i M.empty) T.letters := (T.signed.letters _).mpr ⟨_,_,hi,z,rfl⟩
  obtain ⟨l,W,tip,code⟩ := singleton_word (opp := T.opposite) p
  have st : Step M T.opposite T.group.id (M.ordered i M.empty) (M.ordered M.one l) := by
    rw [T.identity]
    exact empty_step_singleton tip
  refine ⟨_,(T.word_iff _).mpr code,?_⟩
  rw [P.step inv T.group.unit_mem ((T.word_iff _).mpr code) st,P.empty,pos _ hi]
  exact (G.unit_law _ (F.2 _ hi).1).1

theorem signed_dense_diagram (T : SignedGroupChart M k) (hk : M.InfiniteCard k)
    (D : BiMetric G t d) (w : WeightLE G t k) :
    ∃ S E e, DenseHull.HullSet G t S ∧ M.AtMost S k ∧
      Hom T.group G E ∧ M.Map E T.group.carrier S ∧ M.Onto E T.group.carrier S ∧
      ExactDomain T.group e ∧ MetricCuts T.group e ∧
      ∀ x y, M.mem x T.group.carrier → M.mem y T.group.carrier →
        (∀ q : Radius M, q.small e x y ↔ q.small d (M.app E x) (M.app E y)) ∧
        ((∀ q : Radius M, q.small e x y) ↔ M.app E x = M.app E y) := by
  obtain ⟨_,c⟩ := dense_by_weight D.topology w
  obtain ⟨S,h,b⟩ := DenseHull.exists_dense_hull G c (M.refl_bound k) hk
  obtain ⟨E,F,V,o⟩ := signed_hull_projection T h b
  obtain ⟨e,u,m,r⟩ := pull_bimetric D F
  exact ⟨S,E,e,h,b,F,V,o,u,m,r⟩
end IU16410.DouchaMixed
