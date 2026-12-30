import FirstJump.ADMain

/-! Test the theorem on an arbitrary graph on the degree objects of M.
No total lift of that graph to representatives is in the context. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.StatementAudit
noncomputable section
namespace FirstJump.ADClient
universe u
theorem theorem1 (M : Model.{u}) (a : AD M) (d : DC M) (H : M.obj)
    (f : ∀ x : Real M, ∃ u : Real M, ∀ v, M.atPair H (degree x) v ↔ v = degree u)
    (p : ∃ b, ∀ x, TLe b x → ∃ u, read M H (degree x) = degree u ∧ TLe x u) :
    let F := fun x => read M H (degree x)
    (I F ↔ II F) ∧ (I F ↔ III F) ∧ (I F ↔ IV F) :=
  FirstJump.Internal.audited M a d _ (pull_degree f) p

theorem two_tests (M : Model.{u}) (a : AD M) (d : DC M) (H : M.obj)
    (f : ∀ x : Real M, ∃ u : Real M, ∀ v, M.atPair H (degree x) v ↔ v = degree u)
    (p : ∃ b, ∀ x, TLe b x → ∃ u, read M H (degree x) = degree u ∧ TLe x u) :
    (∃ b, ∀ x, TLe b x → ∃ u, read M H (degree x) = degree u ∧ TLe (jump x) u) ↔
      ∀ b, ∃ x, TLe b x ∧ ∃ m, MartinLof x m ∧ ExactNames.LeftCE x m ∧
      ∀ y, read M H (degree x) = degree y → ∃ V W, Program y V ∧
        Program (jump x) W ∧ (∀ j n, stretch (charge W j n) (S j) ≤ pow n) ∧
        ∀ j, OpenAt V j m ∧ ∃ A : M.obj, M.sub A (M.power M.omega) ∧
          (∀ r : Real M, M.mem r.v A ↔ OpenAt V j r ∧ ¬ OpenAt W j r) ∧ FairNull M A :=
  (theorem1 M a d H f p).2.2.trans (ModelStatement.signed (pull_degree f))

theorem interval (M : Model.{u}) (a : AD M) (d : DC M) (H : M.obj)
    (f : ∀ x : Real M, ∃ u : Real M, ∀ v, M.atPair H (degree x) v ↔ v = degree u)
    (p : ∃ b, ∀ x, TLe b x → ∃ u, read M H (degree x) = degree u ∧
       TLe x u ∧ TLe u (jump x)) :
    (∃ b, ∀ x, TLe b x → read M H (degree x) = degree x) ∨
    (∃ b, ∀ x, TLe b x → read M H (degree x) = degree (jump x)) :=
  Internal.graph_interval M a d H f p

theorem strict (M : Model.{u}) (a : AD M) (d : DC M) (H : M.obj)
    (f : ∀ x : Real M, ∃ u : Real M, ∀ v, M.atPair H (degree x) v ↔ v = degree u)
    (p : ∃ b, ∀ x, TLe b x → ∃ u, read M H (degree x) = degree u ∧
       TLe x u ∧ ¬ TLe u x ∧ TLe u (jump x)) :
    ∃ b, ∀ x, TLe b x → read M H (degree x) = degree (jump x) :=
  Internal.strict_interval a d (pull_degree f) p

end FirstJump.ADClient
