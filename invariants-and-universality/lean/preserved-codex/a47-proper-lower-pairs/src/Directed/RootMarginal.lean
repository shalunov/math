import Directed.IdealTest
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

open FirstJump.Minima.Internal

theorem all_roots_avoid (ad : AD M) (h : High J P C) (d : Region M E) (e : AE E) :
    OnCone (fun X => ∀ R, Root J P X R → E R) := by
  let L₀ := fun _ : N M => fun x => ¬E x
  have p : ChoiceDef M L₀ := fun _ x => (d x).neg
  obtain ⟨I,w⟩ := real_choice (P:=fun i => Cost (L₀ i) i) ad
    (fun i y => costD p i i y) e
  let n := Num.norm (V.root M)
  obtain ⟨U,u⟩ := mark_set (fun i b => Mark (entry M I i) i b)
    (IU821FO.markD (entryD (V.const _) n.lo) n.lo n.hi)
  refine ⟨join C U,fun X a R r => ?_⟩
  obtain ⟨W,z,l,t⟩ := (uniform_of_le ((join_r _ _).trans a)).normalize
  have s : Stages X (stage W) :=
    ⟨stageL W,fun _ _ _ g => stage_mono g,l.check z ident.left ident.right.left ident.right.right⟩
  have q (k) (x) : (∃ i, stage W k i x) ↔ OpenAt (entry M I k) k x := by
    rw [←covered,t]
    simp only [OpenAt,u]
  have b (k) : Thin (Edge.lim (stage W)) k :=
    ⟨_,(w k).1,fun x y => (q k x).mp (y k)⟩
  exact byContradiction fun v => Edge.actual_weak ad h ((join_l _ _).trans a) r _
    s b (fun k => (q k R).mpr ((w k).2 R v))

theorem marginal_fair (ad : AD M) (h : High J P C) (a : translated J P)
    (u : regular F) (d : Region M E) :
    idealFull (joint J F P) (fun z => E (fstTape z)) ↔ AE E := by
  obtain ⟨B,p⟩ := u.2.2
  constructor
  · rintro ⟨Y,y⟩
    apply ((a (join B Y)).both (random_ae P)).mono
    rintro R ⟨⟨X,b,w⟩,r⟩
    obtain ⟨σ,m,e⟩ := (p X ((join_l _ _).trans b)).1
    have l := y X ((join_r _ _).trans b) R ⟨r,w⟩
    simp only [fst_join] at l
    have t : law σ (fun _ => E R) := (e (fun _ => E R) (fun _ => d (RV.const R))).mp l
    exact (AE.exists_mem t).choose_spec
  intro z
  obtain ⟨Y,y⟩ := all_roots_avoid ad h d z
  refine ⟨join B Y,fun X b R r => ?_⟩
  obtain ⟨σ,m,e⟩ := (p X ((join_l _ _).trans b)).1
  apply (e (fun y => E (fstTape (join R y))) (fun x => d (fstD ((RV.const R).join x)))).mpr
  apply certain
  intro t
  simp only [fst_join]
  exact y _ ((join_r _ _).trans b) R r

end Observation

end Directed
