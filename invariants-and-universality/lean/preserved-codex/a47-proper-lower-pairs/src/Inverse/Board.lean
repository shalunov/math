import Inverse.Vertices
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

variable {F : Real M → Real M → Prop} {J L : Real M → M.obj} {D₀ H G₀ : M.obj}

/-- At each vertex, arbitrary names in this interval may be used
against any other position. -/
def between (B S Z : Real M) (G₀ : M.obj) (i : N M) (C : Real M) :=
  TLe (join B (share S Z i)) C ∧ TLe C (entry M G₀ i)

def board (J : Real M → M.obj) (B P R T S Z : Real M) (G₀ : M.obj) :=
  (∀ i, inFiber J B (join P R) T (entry M G₀ i) ∧
    TLe (join B (share S Z i)) (entry M G₀ i) ∧ ¬ TLe (entry M G₀ i) (join B (share S Z i)) ∧
    Base (entry M G₀ i) T (entry M G₀ i)) ∧
  ∀ i j, i ≠ j → degree (entry M G₀ i) ≠ degree (entry M G₀ j) ∧
    ∀ C E, between B S Z G₀ i C → between B S Z G₀ j E →
      degree (join C E) = degree T ∧
      Base C (join C E) (entry M G₀ i) ∧ Base E (join C E) (entry M G₀ j)

theorem toBoard (a : array F J B P R T X Z G₀) (p : TLe P B)
    (r : ∀ Y, TLe B Y → ∃ U, MartinLof (jump Y) U ∧ J Y = degree (join P U)) :
    board J B P R T X Z G₀ := by
  have g (i) : Base (entry M G₀ i) T (entry M G₀ i) :=
    rootBase (p.trans (a.2 i).1.1) (r _ (a.2 i).1.1) (a.2 i).1 (TLe.refl _)
  have l (i) : TLe (share X Z i) (entry M G₀ i) := (join_r _ _).trans (a.2 i).2.1
  refine ⟨fun i => ⟨(a.2 i).1,(a.2 i).2.1,(a.2 i).2.2.1,g i⟩,?_⟩
  intro i j e
  have t := ((degree_eq _ _).mp a.1).2
  constructor
  · intro u
    exact (g i).strict (t.trans (rejoin e (l i) ((l j).trans ((degree_eq _ _).mp u).2)))
  intro C E c d
  have w : degree (join C E) = degree T :=
    (degree_eq _ _).mpr ⟨join_le (c.2.trans (g i).below) (d.2.trans (g j).below),
      t.trans (rejoin e (((join_r _ _).trans c.1).trans (join_l _ _))
        (((join_r _ _).trans d.1).trans (join_r _ _)))⟩
  exact ⟨w,(g i).chg c.2 w.symm rfl,(g j).chg d.2 w.symm rfl⟩

theorem vertexJoin (a : board J B P R T X Z G₀) (u : i ≠ j) :
    degree (join (entry M G₀ i) (entry M G₀ j)) = degree T :=
  (show degree _ = _ ∧ _ from (a.2 i j u).2 _ _ ⟨(a.1 i).2.1,TLe.refl _⟩
    ⟨(a.1 j).2.1,TLe.refl _⟩).1

/-- Two lists with model-natural indices. -/
def side (M : Model.{u}) (G₀ : M.obj) (s i : N M) := entry M G₀ (cp s i)

theorem twoLists (a : board J B P R T X Z G₀) :
    (∀ s i, inFiber J B (join P R) T (side M G₀ s i)) ∧
    (∀ s i j, i ≠ j → degree (side M G₀ s i) ≠ degree (side M G₀ s j) ∧
      degree (join (side M G₀ s i) (side M G₀ s j)) = degree T) ∧
    ∀ i j, degree (side M G₀ 0 i) ≠ degree (side M G₀ 1 j) ∧
      degree (join (side M G₀ 0 i) (side M G₀ 1 j)) = degree T := by
  refine ⟨fun _ _ => (a.1 _).1,fun s i j e => ?_,fun i j => ?_⟩
  · have v : cp s i ≠ cp s j := fun h => e (cp_inj h).2
    exact ⟨(a.2 _ _ v).1,vertexJoin a v⟩
  have v : cp 0 i ≠ cp 1 j := fun h => nz (cp_inj h).1.symm
  exact ⟨(a.2 _ _ v).1,vertexJoin a v⟩

/-- The two-list inverse-vertex assertion and the simultaneous lower
join assertion. There is no record or least-predecessor assertion here. -/
theorem printed_vertices (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (A₀ : Real M) :
    ∃ b₀, TLe A₀ b₀ ∧ ∀ B, TLe b₀ B →
      ∃ k, AE (fun r => MartinLof P r ∧ ∀ T, TLe (join k (join P r)) T →
        ∃ S Z G₀, board (composed M H L) B P r T S Z G₀) := by
  obtain ⟨b,r⟩ := printed_roots ad f v h
  refine ⟨join A₀ (join b P),join_l _ _,fun B l => ?_⟩
  have t := (join_r _ _).trans l
  have d : BiRegion M (fun x _ => TLe x x) := by
    intro Γ A x y u _
    exact D.TLe u u
  obtain ⟨k,q⟩ := array_exists ad (composed_degree f g) (translated_comp ad g v h) d
    (fun x => ⟨x,fun _ _ => TLe.refl x⟩) B
  refine ⟨k,((random_ae P).both q).mono ?_⟩
  rintro x ⟨u,m⟩
  refine ⟨u,fun T z => ?_⟩
  obtain ⟨S,Z,G₀,a⟩ := m T z
  exact ⟨S,Z,G₀,toBoard a ((join_r _ _).trans t)
    (fun Y w => r Y (((join_l _ _).trans t).trans w))⟩

end Inverse
