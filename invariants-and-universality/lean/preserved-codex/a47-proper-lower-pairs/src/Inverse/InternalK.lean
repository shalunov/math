import Inverse.Rectangles
import CohenAssembly.Theorem
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {G₀ D₀ H : M.obj} {J L : Real M → M.obj}

theorem scalar_full (ad : AD M) (B : Real M) : fullCat (scalar B) := by
  obtain ⟨D₀,d,t⟩ := CohenAssembly.hidden_base ad B
  refine ⟨D₀,d,fun G l => ?_⟩
  obtain ⟨E,p,r⟩ := t G l
  intro k
  have c : Thin (AllOpen E) k := ⟨E,p _,fun _ z => z _⟩
  apply c.sub
  intro z v
  apply Classical.byContradiction
  intro h
  apply v
  intro V S a b m e
  exact (r z h V S a b m e).trans (join_le (join_r _ _) (join_l _ _))

theorem no_scalar_failure (ad : AD M) (Q : Real M) : ¬scalarFailure Q := by
  rintro ⟨B,w,U,_,d,k⟩
  obtain ⟨V,p,c⟩ := scalar_full ad B
  have a : ChoiceDef M (OpenAt U) := fun i y => openD (RV.const U) i y
  have b : ChoiceDef M (OpenAt V) := fun i y => openD (RV.const V) i y
  obtain ⟨G,e,f⟩ := fusion_near (mixD a b) (mixLocal (localBank U) (localBank V))
    (mixDense (widespreadBank d) (widespreadBank p)) (sample w) (lo w)
  exact k G ((sample_mem w).transfer e) (fun i => (mixZero _ _ _ _).mp (f (cp 0 i)))
    (c _ (fun i => (mixOne _ _ _ _).mp (f (cp 1 i))))

/-- Countably many distinct K cuts, all pair joins equal to the vertex,
and a simultaneous common glb which is a further K cut. -/
theorem simultaneous_K (ad : AD M) (Q : Real M) : OnCone (configuration Q) :=
  (configuration_or_scalar ad Q).resolve_right (no_scalar_failure ad Q)

/-- The full internal K board, with no scalar premise. -/
theorem inverse_K_board (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (Q : Real M) :
    ∃ b₀, TLe Q b₀ ∧ ∀ B, TLe b₀ B →
      ∃ k, AE (fun r => MartinLof P r ∧ ∀ T, TLe (join k (join P r)) T →
        ∃ S Z G₀ D₀, board (composed M H L) B P r T S Z G₀ ∧ rows B S Z G₀ D₀ ∧
          ∀ i C, genericCut B (entry M G₀ i) C → blocked C T (entry M G₀ i) →
            ∀ B' G, degree B' = degree C → degree (join B' G) = degree (entry M G₀ i) →
              ∃ l, ¬Thin (fun z => bad B' G (join (join B' G) z)) l) := by
  obtain ⟨b,r⟩ := printed_roots ad f v h
  obtain ⟨c,w⟩ := weak_upper_cone ad f v h
  refine ⟨join (join Q c) (join b P),(join_l _ _).trans (join_l _ _),fun B l => ?_⟩
  have j := (join_l _ _).trans l
  have y := (join_r _ _).trans l
  have z := (join_r _ _).trans y
  have d : BiRegion M (fun X => configuration (join B X)) :=
    fun x e => configurationD ((RV.const B).join x) e
  obtain ⟨k,q⟩ := array_exists ad (composed_degree f g) (translated_comp ad g v h) d
    (fun X => simultaneous_K ad (join B X)) B
  refine ⟨k,((random_ae P).both q).mono ?_⟩
  rintro x ⟨p,a⟩
  refine ⟨p,fun T e => ?_⟩
  obtain ⟨S,Z,G₀,A⟩ := a T e
  have m := toBoard A z (fun Y l' => r Y (((join_l _ _).trans y).trans l'))
  obtain ⟨D₀,o⟩ := chooseRows (B:=B) (X:=S) (Z:=Z) (G₀:=G₀) ad (fun i => (A.2 i).2.2.2)
  refine ⟨S,Z,G₀,D₀,m,o,fun i C _ t B' G a b => ?_⟩
  have n := m.1 i
  exact positive_fresh_failure (w _ (((join_r _ _).trans j).trans n.1.1)) z n.1 t a b

theorem rectangle_or_fresh (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (Q : Real M) :
    rectangles (composed M H L) P Q ∨ freshFailure Q :=
  (rectangle_reduction ad f g v h Q).imp_right fun u => u.resolve_left (no_scalar_failure ad Q)

end Inverse
