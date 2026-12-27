import IU885Compose
import IU885PadDegree
/-! The degree law uses the computable all-zero real as base.
Its event quantifier is over all internal sets of degrees. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {D Q d p μ R L H c f B A : M}

def Lebesgue (D μ L : M) := (∀ x, Tape x → Computes x (∅ₘ : M)) ∧
  ∀ B, B ∈ₘ L ↔ Sub B D ∧ ∃ A, Complete μ A (IU851.Join.full (model M)) ∧
    ∀ z, z ∈ₘ A ↔ Tape z ∧ ∃ y b, Interleave ∅ₘ z y ∧ DegreeOf y b ∧ b ∈ₘ B

theorem padded_pre (t : DegreeMap D d) (e : Back d B A) (z : M) :
    z ∈ₘ A ↔ Tape z ∧ ∃ y b, Interleave ∅ₘ z y ∧ DegreeOf y b ∧ b ∈ₘ B := by
  constructor
  · intro h
    obtain ⟨k,b,a,m⟩ := (e z).mp h
    obtain ⟨y,v⟩ := interleave_exists ∅ₘ z
    exact ⟨power_spec.mp k,y,b,v,(padded_degree v).mp (((t.2 z b).mp a).2),m⟩
  rintro ⟨k,y,b,v,l,m⟩
  exact (e z).mpr ⟨power_spec.mpr k,b,(t.2 _ _).mpr ⟨k,(padded_degree v).mpr l⟩,m⟩

theorem lebesgue (t : DegreeMap D d) (s : Scope μ Q p) (a : FairImage D d μ L) :
    Lebesgue D μ L := by
  refine ⟨fun x _ => zero_computable x,fun B => ?_⟩
  obtain ⟨A,e⟩ := back d B
  constructor
  · intro k
    have b := ((a B).mp k).1
    exact ⟨b,A,(a.read s t.1 b e).mp k,padded_pre t e⟩
  rintro ⟨b,U,u,z⟩
  obtain rfl : U = A := ZF.ext fun i => (z i).trans (padded_pre t e i).symm
  exact (a.read s t.1 b e).mpr u

def Below (D Y W : M) := ∃ F, MapOn F D Y ∧ MartinImage F Y W

def BelowBorel (D d Y p W : M) := ∃ F, MapOn F D Y ∧ MartinImage F Y W ∧ Liftable d p F

theorem Below.image {Y Z W V : M} (a : Below D Y W) (h : ImageOf Y W Z V H) :
    Below D Z V := by
  obtain ⟨F,f,m⟩ := a
  obtain ⟨G,g,u⟩ := chain f h.1
  exact ⟨G,g,u.martin f g m h⟩

theorem BelowBorel.image {Y Z W V q : M} (a : BelowBorel D d Y p W)
    (j : MapOn p (power ωₘ) Y) (h : ImageOf Y W Z V H) (k : Liftable p q H) :
    BelowBorel D d Z q V := by
  obtain ⟨F,f,m,b⟩ := a
  obtain ⟨G,g,u⟩ := chain f h.1
  exact ⟨G,g,u.martin f g m h,u.liftable j b k⟩
