import RR.ModelCubeSignalMass
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

def More (g : Fn M) (e w p a : N M) :=
  BoundAt (record g) (coordinate (slot e w)) 1 a p

theorem enclose_lower (h : stretch a p < stretch (lo (g (cp i₀ p))) t)
    (r : Enclosed g i₀ p x d) :
    stretch (S (stretch a p)) d ≤ stretch (stretch x t) p := by
  apply ll (stretch_mono _ (Sle.mpr h))
  rw [stretch_swap,stretch_swap x]
  exact stretch_mono _ r.1

theorem stretch_succ (x t : N M) : S (stretch x t) ≤ stretch (S x) t := by
  rw [Sle];exact stretch_lt _ (next _)

theorem stage_strict (h : stretch a p < stretch (lo (g (cp i₀ p))) t)
    (r : Enclosed g i₀ p x d) (q : N M) :
    stretch (S (stretch a (plus p q))) d ≤ stretch (stretch x (plus p q)) t := by
  rw [stretch_assoc,stretch_assoc]
  refine ll (stretch_mono _ (stretch_succ _ _)) ?_
  rw [stretch_swap _ q,stretch_swap _ q,stretch_swap x p]
  exact stretch_mono _ (enclose_lower h r)

theorem limit_strict (v : Brackets g) (s : Enclosed g i₀ (plus m t) x d)
    (u : stretch (S (S (stretch a m))) d ≤ stretch (stretch x m) t) :
    BoundAt (record g) (coordinate i₀) 1 a t := by
  have r := s.2
  rw [stretch_assoc x] at r
  have k := cancel_stretch (ll u r)
  have l : stretch a m < lo (g (cp i₀ (plus m t))) :=
    Sle.mp (ltS.mp (Sle.mp (ll k (v.narrow _ _))))
  apply (Rounding.lt_iff v _ _ _).mpr
  exact ⟨plus m t,by rw [stretch_assoc];exact stretch_lt _ l⟩

theorem enclose_union (v : Brackets g)
    (h : stretch a p < stretch (lo (g (cp i₀ p))) t)
    (j : stretch b q < stretch (lo (g (cp u₀ q))) t)
    (r : Enclosed g i₀ p x d) (s : Enclosed g u₀ q y d)
    (w : Enclosed g v₀ (plus (plus p q) t) z d) (m : plus x y ≤ z) :
    BoundAt (record g) (coordinate v₀) 1 (plus a b) t := by
  have l := stage_strict h r q
  have k := stage_strict j s p
  rw [comm q p] at k
  have c := sum_mono l k
  rw [← stretch_add,sp,ps,← stretch_add,← stretch_add,← stretch_add] at c
  exact limit_strict v w (ll c (stretch_mono _ (stretch_mono _ m)))

theorem joint_block (s : FixedPoint f g) (i j k p q r : N M) :
    ∃ n z, Enclosed g i p (value f n z i) (depth n) ∧
      Enclosed g j q (value f n z j) (depth n) ∧ Enclosed g k r (value f n z k) (depth n) := by
  let x := plus i p
  let y := plus j q
  let w := plus k r
  obtain ⟨n,z,_,_,_,v⟩ := s.2.2 (S (plus x (plus y w))) 0
  have a := leP x (plus y w)
  have b := ll (leP y w) (leQ x (plus y w))
  have c := ll (leQ y w) (leQ x (plus y w))
  exact ⟨n,z,v _ _ (ltS.mpr (ll (leP i p) a)) (ltS.mpr (ll (leQ i p) a)),
    v _ _ (ltS.mpr (ll (leP j q) b)) (ltS.mpr (ll (leQ j q) b)),
    v _ _ (ltS.mpr (ll (leP k r) c)) (ltS.mpr (ll (leQ k r) c))⟩

theorem more_union (s : FixedPoint (lawMap baseTape o) g)
    (v : More g e (extra w (compareAt i₀ 1 1 n)) t a)
    (u : More g e (extra w (compareAt i₀ 0 1 n)) t b) :
    More g e w t (plus a b) := by
  obtain ⟨p,h⟩ := (Rounding.lt_iff s.1 _ _ _).mp v
  obtain ⟨q,j⟩ := (Rounding.lt_iff s.1 _ _ _).mp u
  obtain ⟨_,_,r,y,z⟩ := joint_block s (slot e (extra w (compareAt i₀ 1 1 n)))
    (slot e (extra w (compareAt i₀ 0 1 n))) (slot e w) p q (plus (plus p q) t)
  exact enclose_union s.1 h j r y z (value_union _ _ _ _ _ _ _ _)

end RR.Internal.Cubical
