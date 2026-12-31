import MartinLR.Recovery.SoftAll
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed Triangle
open FirstJump.Coding.Internal (Clock vd Later)
variable {E : Real M} {C β τ μ g : Real M → Real M} {f h : Real M} {l e : N M}
variable {Φ : Real M → M.obj} {Y₀ : Real M → Prop} {o : AddressOrder M}

variable {p b d : N M}

theorem separation_near {u : Real M}
    (a : Separated d r z ∨ Separated d z r) (e : Agree r u d) :
    Separated d u z ∨ Separated d z u := by
  unfold Separated Strip at *
  rwa [←Cubical.rank_agree e]

theorem small_trial (ad : AD M) (p₀ : ProjectionData Φ o Y₀ E i g β C τ μ)
    (pieces : Pieces C i U) (a : Kept U j s)
    (q : Separated l r z ∨ Separated l z r)
    (n k : N M) (F : Real M → Option (N M)) (m : Matches z k F)
    (e : Thin (Excess (data C i) d s n p) (plus (cap l) (S (S (S b))))) :
    Thin (Trial r k F (fun y => ¬SmallMeans (data C i) d n p s y)) b := by
  have w := along_ae ad (actual_grid p₀) (((pieces.2 j).2 s a).1)
  have c := matched_thin (j:=S b) ad q (w _) k F m
  apply ((matched_thin (j:=S b) ad q e k F m).either c).sub
  rintro y ⟨W,Y,y₁,y₂,y₃⟩
  apply or_iff_not_imp_left.mpr
  exact fun j => ⟨W,Y,y₁,y₂,fun v => y₃ (small_means (actual_grid p₀) v (fun h => j ⟨W,Y,y₁,y₂,h⟩))⟩

theorem soft_neighborhood (ad : AD M) (p₀ : ProjectionData Φ o Y₀ E i g β C τ μ)
    (pieces : Pieces C i U) (a : Kept U j s)
    (q : Separated l r z ∨ Separated l z r) (p b : N M) :
    ∃ d, Later fun n => ∃ u, ∀ r' s', Kept U j s' → Agree r r' u → Agree s s' u →
      ∀ k F, Matches z k F → Thin (Trial r' k F
        (fun y => ¬SmallMeans (data C i) d n p s' y)) b := by
  let B := plus (cap l) (S (S (S b)))
  let d := plus (startDepth p B) (S (S (S j)))
  let u := (pieces.2 j).1 d
  let v := ((pieces.2 j).2 s a).1
  refine ⟨d,(soft_start ad (actual_grid p₀) a d u (fun x r => (v d x r).1)
    (S (S p)) (S B)).map ?_⟩
  rintro n ⟨t,e⟩
  refine ⟨plus l t,fun r' s' w y h k F m => ?_⟩
  have L := e s' w (h.mono (leQ ..))
  have V : ∀ c, d ≤ c → Controlled (data C i) c s' :=
    fun c e => ((pieces.2 j).2 _ w).2 c (ll (leQ ..) e)
  have D := highTail_price (p:=S (S (S (S p)))) (j:=S B)
    ad p₀.grid.internal n V (leP ..)
  exact small_trial ad p₀ pieces w (separation_near q (y.mono (leP ..))) n k F m (L.either D)

end MartinLR.Recovery.Hidden
