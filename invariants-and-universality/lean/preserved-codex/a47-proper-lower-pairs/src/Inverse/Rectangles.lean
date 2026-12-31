import Inverse.Family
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

/-- A witness against the fresh section at a single fixed generic. -/
def freshFailure (Q : Real M) :=
  ∃ B G k, TLe Q B ∧ OneGeneric B G ∧
    ¬Thin (fun r => bad B G (join (join B G) r)) k

/-- No universal provider is required to derive this pointwise implication.
The hypothesis is precisely the AE statement of LeastPred.Internal.recover
at the individual presentation. -/
theorem exclude_at (q : weakUpper J P Y) (p : TLe P X)
    (u : inFiber J X (join P R) T Y) (b : degree B = degree C)
    (g : degree (join B G) = degree Y)
    (r : AE (fun z => ∀ V W, TLe V (join (join B G) z) → TLe W (join (join B G) z) →
      MartinLof (join B V) W → TLe G (join (join B V) W) → TLe G (join B V))) :
    ¬blocked C T Y := by
  intro a
  obtain ⟨k,l⟩ := positive_fresh_failure q p u a b g
  apply l
  apply (r k).sub
  rintro z ⟨V,W,x,y,e,t,n⟩ s
  exact n (s _ _ x y e t)

theorem least_or_fresh (q : weakUpper J P Y) (p : TLe P X)
    (u : inFiber J X (join P R) T Y) (a : Base Y T Y)
    (c : genericCut Q Y C) : Least C T Y ∨ freshFailure Q := by
  by_cases t : blocked C T Y
  · obtain ⟨l,_,_,b,g,m,v,h⟩ := c
    obtain ⟨k,r⟩ := positive_fresh_failure q p u t m v
    exact .inr ⟨b,g,k,l.trans ((degree_eq _ _).mp m).2,h,r⟩
  exact .inl ((least_test (a.chg c.2.1 rfl rfl)).mpr t)

/-- A board with all printed K row data, simultaneous least comparisons
at every generic cut above B, and exact Pair outputs across all rows. -/
def rectangle (J : Real M → M.obj) (B P R T X Z : Real M) (G₀ H : M.obj) :=
  board J B P R T X Z G₀ ∧ rows B X Z G₀ H ∧ exactPairs (M:=M) G₀ H ∧
    ∀ i C, genericCut B (entry M G₀ i) C → Least C T (entry M G₀ i)

theorem rectangle_of_minima (a : board J B P R T X Z G₀) (h : rows B X Z G₀ H)
    (m : ∀ i C, genericCut B (entry M G₀ i) C → Least C T (entry M G₀ i)) :
    rectangle J B P R T X Z G₀ H := by
  refine ⟨a,h,(all_rows_test a h).mpr ?_,m⟩
  intro i s
  have c := ((h i).member s).lower (join_l _ _)
  have l := m _ _ c.generic
  exact (least_test l.1).mp l

def rectangles (J : Real M → M.obj) (P Q : Real M) :=
  ∃ b₀, TLe Q b₀ ∧ ∀ B, TLe b₀ B →
    ∃ k, AE (fun r => MartinLof P r ∧ ∀ T, TLe (join k (join P r)) T →
      ∃ X Z G₀ H, rectangle J B P r T X Z G₀ H)

/-- The two remaining alternatives are literal scalar counterexamples,
with no joint choice, simultaneity or actual-root hypothesis. -/
theorem rectangle_reduction (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (Q : Real M) :
    rectangles (composed M H L) P Q ∨ scalarFailure Q ∨ freshFailure Q := by
  by_cases s : scalarFailure Q
  · exact .inr (.inl s)
  by_cases t : freshFailure Q
  · exact .inr (.inr t)
  left
  obtain ⟨b,r⟩ := printed_roots ad f v h
  obtain ⟨c,w⟩ := weak_upper_cone ad f v h
  refine ⟨join (join Q c) (join b P), (join_l _ _).trans (join_l _ _),fun B l => ?_⟩
  have j := (join_l _ _).trans l
  have y := (join_r _ _).trans l
  have z := (join_r _ _).trans y
  have u := (join_l _ _).trans j
  have d : BiRegion M (fun X => configuration (join B X)) :=
    fun x e => configurationD ((RV.const B).join x) e
  have k (X) : OnCone (configuration (join B X)) := by
    rcases configuration_or_scalar ad (join B X) with a|⟨U,m,V,p,q⟩
    · exact a
    exact (s ⟨U,m,V,u.trans ((join_l _ _).trans p),q⟩).elim
  obtain ⟨k',q⟩ := array_exists ad (composed_degree f g) (translated_comp ad g v h) d k B
  refine ⟨k',((random_ae P).both q).mono ?_⟩
  rintro x ⟨p,a⟩
  refine ⟨p,fun T e => ?_⟩
  obtain ⟨S,Z,G₀,A⟩ := a T e
  have m := toBoard A z (fun Y l' => r Y (((join_l _ _).trans y).trans l'))
  obtain ⟨D₀,H⟩ := chooseRows (B:=B) (X:=S) (Z:=Z) (G₀:=G₀) ad (fun i => (A.2 i).2.2.2)
  refine ⟨S,Z,G₀,D₀,rectangle_of_minima m H ?_⟩
  intro i C o
  have n := m.1 i
  rcases least_or_fresh (w _ (((join_r _ _).trans j).trans n.1.1)) z n.1 n.2.2.2 o with
    a|⟨U,G,k,p,q⟩
  · exact a
  exact (t ⟨U,G,k,u.trans p,q⟩).elim

end Inverse
