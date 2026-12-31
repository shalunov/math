import MartinLR.Recovery.SmallMeans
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

theorem actual_grid (p : ProjectionData Φ o Y₀ E i g β C τ μ) :
    GridTables (tables C) (chartRow i) :=
  ⟨p.internal,p.grid.internal,fun x => (p.family x).valid,fun x => (p.family x).cube⟩

theorem rare_bad (ad : AD M) (p₀ : ProjectionData Φ o Y₀ E i g β C τ μ)
    (pieces : Pieces C i U) (a : Kept U j s) (u : Strip l r) (v : Strip l z)
    (t : MartinLof x z) (q : r ≠ z) (n k : N M) (F : Real M → Option (N M))
    (m : Matches z k F) (e : Thin (Trial r k F (Excess (data C i) d s n p)) (S b)) :
    Thin (Trial r k F (fun y => ¬SmallMeans (data C i) d n p s y)) b := by
  obtain ⟨D,L⟩ := uniform_separation ad u v t q
  have w := along_ae ad (actual_grid p₀) (((pieces.2 j).2 s a).1)
  have c := L (S b) _ (w _) k F m
  apply (e.either c).sub
  rintro y ⟨W,Y,y₁,y₂,y₃⟩
  apply or_iff_not_imp_left.mpr
  exact fun j => ⟨W,Y,y₁,y₂,fun v => y₃ (small_means (actual_grid p₀) v (fun h => j ⟨W,Y,y₁,y₂,h⟩))⟩

theorem mean_obstruction (ad : AD M)
    (p₀ : ProjectionData Φ o Y₀ E i g β C τ μ) (pieces : Pieces C i U)
    (t : Strip l z) (v : MartinLof x z)
    (a : Obstruction E β C i U l j e w x f z h r s) (p b : N M) :
    ∃ d, (∀ s, Kept U j s → ∀ u, d ≤ u → Controlled (data C i) u s) ∧
      Later fun n => ∃ k m L, Correct z k (Triangle.table m L) ∧
        High f e (lo (lo i)) n w (hi i) k m L ∧
        TruePrice E β C (strong (data C i)) x z h i n w k m L ∧
        Nearby E β C i U l j w x r s n k m L ∧
        Thin (Trial r k (Triangle.table m L) (fun y =>
          ¬SmallMeans (data C i) d (S n) p s y)) b := by
  obtain ⟨d,u,q⟩ := excess_obstruction ad p₀ pieces t v a p (S b)
  refine ⟨d,u,q.map ?_⟩
  rintro n ⟨k,m,L,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨k,m,L,h₁,h₂,h₃,h₄,rare_bad ad p₀ pieces a.2.2.1 a.2.1 t v a.1
    (S n) k _ (correct_matches h₁) h₅⟩

end MartinLR.Recovery.Hidden
