import IU13BDownTruth

namespace IU13B.ModelBT.Wadge.Projective.Short
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U r K f b z p q x y u v : M.obj}
set_option maxHeartbeats 1200000

open Candidate IU11121.Forcing.Syntax

/-! The seven bound objects are, in order of introduction, the carrier,
the order graph, the read tuple, the membership guard, the first graph,
the universal Borel relation, and the Borel reading. The only free
arguments are x, y and the real w. Neither A nor its trace name occurs. -/
def inputs (M : ZFCModel.{0}) (x y w : M.obj) := push x (push y (M.env w))
def data (M : ZFCModel.{0}) (C E r K f U b x y w : M.obj) :=
  push b (push U (push f (push K (push r (push E (push C (inputs M x y w)))))))

def Compiles (M : ZFCModel.{0}) (yes : Bool) (ψ : Formula) :=
  ∀ s, ψ.holds M.mem s ↔ Can M yes (s 6) (s 5) (s 4) (s 3) (s 2) (s 1) (s 0) (s 7) (s 8)

theorem compiler (M : ZFCModel.{0}) (yes : Bool) : ∃ ψ, Compiles M yes ψ :=
  dCan M yes 6 5 4 3 2 1 0 7 8

def sentence (θ ψ : Formula) :=
  ex (ex (ex (ex (ex (ex (ex (both θ ψ)))))))

def Inner (M : ZFCModel.{0}) (T : M.obj) (θ ψ : Formula) (x y w : M.obj) :=
  ∃ C, M.mem C T ∧ ∃ E, M.mem E T ∧ ∃ r, M.mem r T ∧
    ∃ K, M.mem K T ∧ ∃ f, M.mem f T ∧ ∃ U, M.mem U T ∧ ∃ b, M.mem b T ∧
      Sat M T M.mem (data M C E r K f U b x y w) θ ∧ Sat M T M.mem (data M C E r K f U b x y w) ψ

theorem sat_ex (M : ZFCModel.{0}) (T : M.obj) (s : Nat → M.obj) (φ : Formula) :
    Sat M T M.mem s (ex φ) ↔ ∃ x, M.mem x T ∧ Sat M T M.mem (push x s) φ := by
  change (¬∀ x, M.mem x T → ¬ Sat M T M.mem (push x s) φ) ↔ _
  rw [not_forall]
  exact exists_congr fun _ => not_imp.trans (and_congr Iff.rfl not_not)

theorem sat_both (M : ZFCModel.{0}) (T : M.obj) (s : Nat → M.obj) (θ ψ : Formula) :
    Sat M T M.mem s (both θ ψ) ↔ Sat M T M.mem s θ ∧ Sat M T M.mem s ψ := by
  change (¬(Sat M T M.mem s θ → ¬Sat M T M.mem s ψ)) ↔ _
  simp only [not_imp,not_not]

theorem sentence_iff (M : ZFCModel.{0}) (T : M.obj) (θ ψ : Formula) (x y w : M.obj) :
    Sat M T M.mem (inputs M x y w) (sentence θ ψ) ↔ Inner M T θ ψ x y w := by
  unfold sentence Inner data
  simp only [sat_ex,sat_both]

theorem asserts {yes : Bool} {θ ψ : Formula} {E w : M.obj} (code : Compiles M yes ψ)
    (schema : θ.holds M.mem (data M C E r K f U b x y w)) (h : Can M yes C E r K f U b x y) :
    (sentence θ ψ).holds M.mem (inputs M x y w) := by
  unfold sentence
  simp only [holds_ex,holds_both]
  exact ⟨C,E,r,K,f,U,b,schema,(code _).mpr h⟩

def Reports (M : ZFCModel.{0}) (θ ψ : Formula) (x y w : M.obj) :=
  ∃ T, M.isTrans T ∧ M.Equinum M.omega T ∧ M.sub M.omega T ∧
    M.mem x T ∧ M.mem y T ∧ M.mem w T ∧ Inner M T θ ψ x y w

theorem reports_iff (M : ZFCModel.{0}) (θ ψ : Formula) (x y w : M.obj) :
    Reports M θ ψ x y w ↔ CandidateTruth M (sentence θ ψ) w x y := by
  unfold Reports CandidateTruth
  simp only [←sentence_iff,inputs]

end IU13B.ModelBT.Wadge.Projective.Short
