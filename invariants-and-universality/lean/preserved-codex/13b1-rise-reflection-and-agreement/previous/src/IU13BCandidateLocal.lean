import IU13BCandidateSearch

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

open Columns

theorem more (hn : M.mem n M.omega) (hi : M.mem i M.omega) :
    ∃ l, M.mem l M.omega ∧ M.sub n l ∧ M.mem i l := by
  obtain ⟨l,hl,s,d⟩ := two_lengths hn (M.laws.infinity.1.2 _ hi)
  exact ⟨_,hl,s,d _ ((M.mem_succ _ _).mpr (.inr rfl))⟩

theorem challenge_local (p : Pairing M h) (ht : M.mem t M.omega)
    (hg : M.mem g M.omega) (hu : M.mem u M.omega) (hv : M.mem v M.omega)
    (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega)
    (q : Challenge M M.omega M.empty h t g u v A c f x y a b) :
    ∃ l, M.mem l M.omega ∧ ∀ x' y' a' b', M.Map a' M.omega M.omega → M.Map b' M.omega M.omega →
      same M l x x' → same M l y y' → extendsAt M l a a' → extendsAt M l b b' →
        Challenge M M.omega M.empty h t g u v A c f x' y' a' b' := by
  obtain ⟨r,w,n,s,ent,test,⟨rx,ry⟩,i,j,k,m,hi,rfl,ki,mj,z⟩ := q
  have hn := (pair_domain mb ent).2
  obtain ⟨dx,hx,px⟩ := slot_total p hg hu hn
  obtain ⟨dy,hy,py⟩ := slot_total p hg hv hn
  obtain ⟨dz,hz,pz⟩ := slot_total p ht (pair_domain mb mj).2 (pair_domain mb ki).2
  obtain ⟨_,ha,l1,d1⟩ := more hn hn
  obtain ⟨_,hb,l2,d2⟩ := more ha M.laws.infinity.1.1
  obtain ⟨_,hc,l3,d3⟩ := more hb hi
  obtain ⟨_,hd,l4,d4⟩ := more hc (M.laws.infinity.1.2 _ hi)
  obtain ⟨_,he,l5,d5⟩ := more hd hx
  obtain ⟨_,hf,l6,d6⟩ := more he hy
  obtain ⟨l,hl,l7,d7⟩ := more hf hz
  refine ⟨l,hl,?_⟩
  intro x' y' a' b' ma' mb' sx sy ea eb
  obtain ⟨r',w',s'⟩ := split p ma'
  have eq (i) (m : M.mem i l) :=
    locality p ma ma' s s' (M.omega_ord.1 _ hl i m) (ea i m)
  have entry {i j} (e : M.atPair b i j) (q : M.mem i l) : M.atPair b' i j := by
    rw [←map_at mb e,eb _ q]
    exact (mb'.2 _ (pair_domain mb e).1).2
  have nl := l7 _ (l6 _ (l5 _ (l4 _ (l3 _ (l2 _ d1)))))
  have sub := M.omega_ord.2.1 _ hl _ nl
  refine ⟨r',w',n,s',entry ent (l7 _ (l6 _ (l5 _ (l4 _ (l3 _ d2))))),
    Columns.finite_test test s.1 s'.1 (fun _ m => (eq _ (sub _ m)).1) (fun _ m => (eq _ (sub _ m)).2),
    ⟨?_,?_⟩,i,_,k,m,hi,rfl,entry ki (l7 _ (l6 _ (l5 _ (l4 _ d3)))),
      entry mj (l7 _ (l6 _ (l5 _ d4))),?_⟩
  · rw [← sx _ nl,rx,read p px,read p px]
    exact (eq _ (l7 _ (l6 _ d5))).1
  · rw [← sy _ nl,ry,read p py,read p py]
    exact (eq _ (l7 _ d6)).1
  rw [read p pz] at z ⊢
  exact fun y => z ((eq _ d7).1.mpr y)

end IU13B.ModelBT.Wadge.Projective.Candidate
