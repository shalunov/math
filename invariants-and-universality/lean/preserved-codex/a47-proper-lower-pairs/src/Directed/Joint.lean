import Directed.Persist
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


/-- The exceptional set is uniform over all possible common
computations from the fixed endpoint X, including nonstandard programs. -/
theorem fresh_common (ad : AD M) (X B : Real M) :
    AE (fun Y => ∀ V, TLe V X → TLe V (join B Y) → TLe V B) := by
  let E := fun i Y => TLe (Program.readout X i) (join B Y) → TLe (Program.readout X i) B
  have d : ChoiceDef M E := by
    intro Γ A i y a b
    let t := Program.readoutD (RV.const X) a
    exact (D.TLe t ((RV.const B).join b)).imp (D.TLe t (RV.const B))
  have v (i) : AE (E i) := (fresh_le ad (Program.readout X i) B).mono fun _ h => h.mp
  apply (all_fair ad d v).mono
  intro Y t V l
  obtain ⟨i,rfl⟩ := below_index l
  exact t i

/-- The uniform letter can be obtained by re-encoding a digit marginal.
The left endpoint must already be fixed in this calculation. -/
theorem Marginal.common {Y : Real M → Real M} (m : Marginal k Y)
    (ad : AD M) (l : TLe B X) :
    AE (fun Z => glb X (join B (Y Z)) B) := by
  apply (m.1.both (m.pull (fresh_common ad X B))).mono
  rintro Z ⟨p,t⟩
  have s := ((degree_eq _ _).mp (join_eq_degree (rfl : degree B = _) p)).1
  exact ⟨l,join_l _ _,fun _ a b => t _ a (b.trans s)⟩

/-- The ML test used by the printed conditional argument is a test
for equality to a fixed output, on a variable input. -/
def AtomAvoid (B X V : Real M) :=
  ∀ U e, TLe U X → ¬TLe U B → ¬LeastPredecessor.Internal.atom e B U V

theorem atom_fair (ad : AD M) (X B : Real M) : AE (AtomAvoid B X) := by
  apply (fresh_common ad X B).mono
  exact fun _ h _ _ a b c => b (h _ a (implement_le c))

theorem atom_meet (v : AtomAvoid B X V) (l : TLe B X) : glb X (join B V) B := by
  refine ⟨l,join_l _ _,fun U u b => ?_⟩
  obtain ⟨e,q⟩ := LeastPredecessor.Internal.program_of_le b
  exact not_not.mp fun n => v U e u n q

namespace Design
variable {d : Design M} {s₀ : Seed M}

theorem Common.null_witness (t : d.Common s₀ i j) :
    ∃ U e, TLe U (leftAt s₀ i) ∧ ¬TLe U s₀.base ∧
      (∀ k, Thin (LeastPredecessor.Internal.atom e s₀.base U) k) ∧
      LeastPredecessor.Internal.atom e s₀.base U (perm s₀.label (d.right s₀) j) := by
  obtain ⟨U,a,b,c⟩ := t
  obtain ⟨e,v⟩ := LeastPredecessor.Internal.program_of_le b
  exact ⟨U,e,a,c,LeastPredecessor.Internal.atom_null _ c,v⟩

/-- An unconditional common-output estimate for genuinely independent
extensions. No independence of the actual two chart positions follows. -/
theorem independent_pair (ad : AD M) (d : Design M)
    (m : d.Marginals B R) (i j : N M) :
    AE (fun Z => AE (fun Y =>
      glb (leftAt (d.seed B R Z) i) (d.rightAt (d.seed B R Y) j) B)) :=
  certain fun _ => (m.2 j).common ad (join_l _ _)
end Design

end Directed
