import Inverse.Competing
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

variable {G₀ H : M.obj} {J L : Real M → M.obj}

def missingRows (Q : Real M) := OnCone (fun Y => ¬configuration Q Y)

def prepare (B X Y : Real M) :=
  OnCone (configuration (join B X)) → configuration (join B X) Y

theorem prepareD (B : Real M) : BiRegion M (prepare B) :=
  fun x y => (coneD configurationD ((RV.const B).join x)).imp
    (configurationD ((RV.const B).join x) y)

theorem prepareCone (B X : Real M) : OnCone (prepare B X) := by
  by_cases a : OnCone (configuration (join B X))
  · obtain ⟨c,q⟩ := a
    exact ⟨c,fun y u _ => q y u⟩
  exact ⟨X,fun _ _ h => (a h).elim⟩

/-- Either a single lower parameter has no K configuration on a cone,
or one internal sequence codes all the rows. The exceptional alternative
concerns a theorem of Chapter 8 and its countable strengthening. -/
theorem assemble (ad : AD M) (d : array (prepare B) J B P R T X Z G₀) :
    (∃ i, missingRows (join B (share X Z i))) ∨ ∃ H, rows B X Z G₀ H := by
  by_cases t : ∀ i, OnCone (configuration (join B (share X Z i)))
  · exact .inr (chooseRows ad fun i => (d.2 i).2.2.2 (t i))
  obtain ⟨i,p⟩ := Classical.not_forall.mp t
  exact .inl ⟨i,negativeCone ad configurationD configuration_closed _ p⟩

def exactPairs (G₀ H : M.obj) :=
  ∀ i j s t, i ≠ j →
    ∃ U V, decoder (memberAt (entry M H i) s) (memberAt (entry M H j) t) = some (U,V) ∧
      degree U = degree (entry M G₀ i) ∧ degree V = degree (entry M G₀ j)

theorem all_rows_test (a : board J B P R T X Z G₀) (h : rows B X Z G₀ H) :
    exactPairs (M:=M) G₀ H ↔
      ∀ i s, ¬blocked (memberAt (entry M H i) s) T (entry M G₀ i) := by
  constructor
  · intro p i s
    have e : i ≠ S i := fun v => nlt (.inl v.symm) (next _)
    exact ((compare_rows a h e s s).mp (p i _ s s e)).1
  exact fun u i j s t e => (compare_rows a h e s t).mpr ⟨u i s,u j t⟩

/-- Pointwise consequences at a prepared board. No independence of
row choices or conull assertion at the particular root is presumed. -/
def alternatives (B T X Z : Real M) (G₀ : M.obj) :=
  (∃ i, missingRows (join B (share X Z i))) ∨
  ∃ H, rows B X Z G₀ H ∧ (exactPairs (M:=M) G₀ H ∨
    ∃ i s, blocked (memberAt (entry M H i) s) T (entry M G₀ i))

theorem printed_assembly (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (A₀ : Real M) :
    ∃ b₀, TLe A₀ b₀ ∧ ∀ B, TLe b₀ B →
      ∃ k, AE (fun r => MartinLof P r ∧ ∀ T, TLe (join k (join P r)) T →
        ∃ S Z G₀, board (composed M H L) B P r T S Z G₀ ∧
          alternatives B T S Z G₀) := by
  obtain ⟨b,r⟩ := printed_roots ad f v h
  refine ⟨join A₀ (join b P),join_l _ _,fun B l => ?_⟩
  have t := (join_r _ _).trans l
  obtain ⟨k,q⟩ := array_exists ad (composed_degree f g) (translated_comp ad g v h)
    (prepareD B) (prepareCone B) B
  refine ⟨k,((random_ae P).both q).mono ?_⟩
  rintro x ⟨u,m⟩
  refine ⟨u,fun T z => ?_⟩
  obtain ⟨S,Z,G₀,a⟩ := m T z
  have p := toBoard a ((join_r _ _).trans t)
    (fun Y w => r Y (((join_l _ _).trans t).trans w))
  refine ⟨S,Z,G₀,p,?_⟩
  rcases assemble ad a with w|⟨D₀,w⟩
  · exact .inl w
  refine .inr ⟨D₀,w,?_⟩
  rw [all_rows_test p w]
  by_cases e : ∀ i s, ¬blocked (memberAt (entry M D₀ i) s) T (entry M G₀ i)
  · exact .inl e
  obtain ⟨i,y⟩ := Classical.not_forall.mp e
  obtain ⟨s,j⟩ := Classical.not_forall.mp y
  exact .inr ⟨_,_,not_not.mp j⟩

end Inverse
