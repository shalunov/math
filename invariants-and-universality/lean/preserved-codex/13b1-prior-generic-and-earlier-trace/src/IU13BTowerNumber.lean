import IU13BTowerOrderReal

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


theorem numbered (o : M.Ordinal κ) (k : Diagram M d π ρ A f)
    (m : M.Map f A κ) (l : M.AtMost A n) (hn : M.mem n M.omega) :
    ∃ t p, M.mem t M.omega ∧ M.Map p A t ∧ M.Onto p A t ∧ Diagram M d π ρ A p := by
  obtain ⟨Y,r⟩ := image_graph m
  obtain ⟨q,b,h⟩ := r (ZFCModel.trans l (sub_bound (M.omega_ord.1 _ hn)))
  have e : M.Map f A Y :=
    ⟨m.1,fun _ i => ⟨(h _).mpr ⟨_,i,rfl⟩,(m.2 _ i).2⟩⟩
  obtain ⟨t,z,v,u,_,c⟩ := IU13B1.Hulls.compress o q b
  obtain ⟨p,t₀,j⟩ := compose e u.1
  have full : M.Onto p A t := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := u.2 _ hi
    obtain ⟨a,ha,rfl⟩ := (h _).mp hy
    exact ⟨a,ha,j.equal e u.1 t₀ ha⟩
  have lt : M.mem t M.omega := by
    apply (ord_compare (ord_mem M.laws.omegaOne_spec.1.1 v) M.omega_ord).resolve_left
    exact fun big => smaller M.omega_card hn (ZFCModel.trans (sub_bound big)
      (ZFCModel.trans (size_of_range t₀ full) l))
  refine ⟨t,p,lt,t₀,full,?_⟩
  intro a b₁ i y
  rw [j.equal e u.1 t₀ i,j.equal e u.1 t₀ y,c _ _ (e.2 _ i).1 (e.2 _ y).1]
  exact k _ _ i y

theorem expand (o : M.Ordinal κ) (s : M.Map p A n) (u : M.Onto p A n)
    (h : Diagram M d π ρ A p) (m : M.Map f A κ) (q : Diagram M d π ρ A f) :
    Form M A κ n p f := by
  obtain ⟨_,r⟩ := M.relate n κ (push p (M.env f))
    (fun t => ∃ i, M.atPair (t 2) i (t 0) ∧ M.atPair (t 3) i (t 1)) (by int16410)
  change M.Rel _ _ _ (fun i y => ∃ j, M.atPair p j i ∧ M.atPair f j y) at r
  obtain ⟨a,j,k⟩ := select r (by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := u i hi
    exact ⟨_,(m.2 _ hy).1,_,(s.2 _ hy).2,(m.2 _ hy).2⟩)
  have eq (i) (z : M.mem i A) : M.app a (M.app p i) = M.app f i := by
    obtain ⟨t,y,b⟩ := k _ (s.2 _ z).1
    have l := (pair_domain s y).1
    rw [←map_at m b]
    rcases o.2.2 _ _ (m.2 _ l).1 (m.2 _ z).1 with r₀|r₀|r₀
    · exact r₀
    · have b₀ := (h _ _ l z).mpr ((q _ _ l z).mp r₀)
      rw [map_at s y] at b₀
      exact (not_self M _ b₀).elim
    have b₀ := (h _ _ z l).mpr ((q _ _ z l).mp r₀)
    rw [map_at s y] at b₀
    exact (not_self M _ b₀).elim
  refine ⟨s,a,⟨j,?_⟩,?_⟩
  · intro i t x y b e r₀
    obtain ⟨v,l,rfl⟩ := u _ (pair_domain j b).1
    obtain ⟨z,w,rfl⟩ := u _ (pair_domain j e).1
    rw [←map_at j b,←map_at j e,eq _ l,eq _ w]
    exact (q _ _ l w).mpr ((h _ _ l w).mp r₀)
  intro i t y
  have z := (pair_domain s y).1
  have r₀ := (j.2 _ (s.2 _ z).1).2
  rw [eq _ z,map_at s y] at r₀
  exact ⟨_,r₀,(m.2 _ z).2⟩

end IU13B1.Towers
