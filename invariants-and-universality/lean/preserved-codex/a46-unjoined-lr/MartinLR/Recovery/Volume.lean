import MartinLR.Recovery.Tile
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {a : Real M}

theorem three_le_four (M : Model.{u}) : S (S (1:N M)) ≤ pow (S 1) := by
  rw [pow,show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_zero,ps,p0,ps,ps,p0]
  exact le_of_lt (next _)

theorem row_bound {F : N M → N M → Prop}
    (d : SeqDef M F) (l : ∀ i w, F i w → Level n w)
    (e : ∀ i, count (F i) ≤ pow k) (m : N M) :
    count (Rows F m) ≤ stretch m k := by
  apply D.ind (r:=fun i => count (Rows F i) ≤ stretch i k) _ _ _ m
  · let i := Num.norm (V.root M)
    exact (SeqDef.size (F:=Rows F) d.rows i).le (stretchD i (Num.const _))
  · rw [no_rows,zero_stretch]
    exact refl _
  intro i u
  apply ll (rows_s d l i)
  have q : S i = i +ₙ 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]
  rw [q,stretch_add]
  exact sum_mono u (e i)

theorem edge_cyl (h : Lift a b (join y x)) (n : N M) :
    edge a b n (Cyl x (ev n)) (Cyl y (ev n)) := by
  obtain ⟨f,d⟩ := (lift_join ..).mp h
  obtain ⟨p,q⟩ := split_agree (agreeCyl (sample_mem (Cyl x (ev n))))
  obtain ⟨r,s⟩ := split_agree (agreeCyl (sample_mem (Cyl y (ev n))))
  refine ⟨⟨y,rfl⟩,?_,?_⟩
  · unfold front
    rw [←rank_agree p,←rank_agree r]
    exact f n
  unfold hidden
  rw [←rank_agree q,←rank_agree s,d]

def Shadow (H P : Real M → Prop) (y : Real M) := ∃ x, H (join y x) ∧ P x

theorem shadow_thin (a b : Real M) (d : Region M P) (l : Local n P)
    (t : Thin P (S 1 +ₙ j)) : Thin (Shadow (Lift a b) P) j := by
  have e : Local (ev n) P := fun _ _ h => l _ _ (h.mono (leP ..))
  have g := clopen_price d e t
  obtain ⟨p,h⟩ := size_card d (ev n)
  let F := fun i => edge a b n (val M p i)
  have r : SeqDef M F := fun i q => edgeD _ _ _ (Num.val (V.const _) i) q
  have s (i w) (v : F i w) : Level (ev n) w := v.1
  let B := Rows F (size P (ev n))
  let Q := fun y => B (Cyl y (ev n))
  have c : Region M Q := fun y => SeqDef.rows r (Num.const _) (cylD y (Num.const _))
  have u : Local (ev n) Q := by
    intro z y a' v
    unfold Q
    rw [←cyl_eq a']
    exact v
  have w : size Q (ev n) ≤ count B := by
    apply (size_card c _).subset (rows_card r s _)
    rintro _ ⟨z,rfl,v⟩
    exact v
  have q : Thin Q j := by
    apply clopen_thin c u
    apply ll (stretch_mono j (ll w (row_bound r s
      (k:=S 1) (fun _ => ll (edge_three ..) (three_le_four _)) _)))
    rwa [←stretch_assoc]
  apply q.sub
  rintro y ⟨x,v,z⟩
  obtain ⟨i,a',b'⟩ := (h.2 (Cyl x (ev n))).mp ⟨x,rfl,z⟩
  exact ⟨i,a',show edge a b n (val M p i) _ from b'.symm ▸ edge_cyl v n⟩

theorem lift_volume (a b : Real M) : VolumeBound (Lift a b) (S 1) := by
  intro j n P d l t
  apply (shadow_thin a b d l t).sub
  intro y u
  obtain ⟨z,v⟩ := lift_onto a b y
  exact ⟨z,v,u z v⟩

theorem lift_pull (u : TLe a x) (v : TLe b x) (R : Real M → Real M → Prop)
    (h : MartinLof x m) (l : Least (Blocks LexLE R) P m) :
    ∃ z, Lift a b (join m z) ∧ MartinLof x z ∧ Least (Blocks LexLE R) (Back (Lift a b) P) z :=
  pull_minimum (lift_closed u v) (lift_volume a b) (lift_reflects a b x R) h l
end Triangle
end MartinLR.Recovery
