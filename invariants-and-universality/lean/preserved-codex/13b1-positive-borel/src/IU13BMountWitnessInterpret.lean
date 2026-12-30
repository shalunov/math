import IU13BMountPolicyCodeRecordedGames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

def test (N : ZFCModel.{0}) (φ : Formula) (U δ z a : N.obj) :=
  sharpClassSat N.mem (fun t => N.mem t U) (push δ (push z (fun _ => a))) φ

theorem test_def (N : ZFCModel.{0}) (φ : Formula) (H d z a : Nat) :
    N.D (fun r => test N φ (r H) (r d) (r z) (r a)) := by
  let arg := push d (push z (fun _ => a))
  refine ⟨sharpRelativize (.mem 0 1) H (sharpRename arg φ),?_⟩
  intro r
  rw [sharp_relativize]
  change sharpClassSat N.mem (fun t => N.mem t (r H)) r (sharpRename arg φ) ↔ _
  have rename (ψ : Formula) (k : Nat → Nat) (s : Nat → N.obj) :
      sharpClassSat N.mem (fun t => N.mem t (r H)) s (sharpRename k ψ) ↔
      sharpClassSat N.mem (fun t => N.mem t (r H)) (s ∘ k) ψ := by
    induction ψ generalizing k s with
    | eq _ _ | mem _ _ | bot => rfl
    | imp _ _ i j => exact imp_congr (i _ _) (j _ _)
    | all p ih =>
      have same (x : N.obj) : push x s ∘ push 0 (fun i => k i + 1) = push x (s ∘ k) := by
        funext n
        cases n <;> rfl
      exact forall_congr' fun x => imp_congr Iff.rfl
        ((ih (push 0 (fun i => k i + 1)) (push x s)).trans (by rw [same]))
  have eq : r ∘ arg = push (r d) (push (r z) (fun _ => r a)) := by
    funext n
    rcases n with _|(_|n) <;> rfl
  exact (rename φ arg r).trans (by rw [eq]; rfl)

def Defines (φ : Formula) :=
  ∀ (N : ZFCModel.{0}) U δ z a, N.isTrans U → N.mem δ U → N.mem z U → N.mem a U →
    (test N φ U δ z a ↔ query N U δ z a)

theorem represents : ∃ φ, Defines φ := by
  obtain ⟨φ,hφ⟩ := query_code
  refine ⟨φ,?_⟩
  intro N U δ z a tr du zu au
  exact hφ N U tr (push δ (push z (fun _ => a))) (by
    rintro (_|(_|n))
    · exact du
    · exact zu
    exact au)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
