import IU8111Cost
import IU8111Play

/-! The bank of strategies and equality of the two internal cuts. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def HasEscape (M : Model.{u}) (F : M.obj) (k a : N M) :=
  ∃ g : M.obj, Escapes M F k a (val M g)

theorem bank (ac : SequenceChoice M) (F : M.obj) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a,
      HasEscape M F k a → ¬ LocalCap M F b k a := by
  let P := fun i : N M => fun s => HasEscape M F (lo i) (hi i) →
    Escapes M F (lo i) (hi i) s
  have d : DefRel M P := by
    intro Γ A i t u v
    apply D.imp _ (escapesD F u.lo u.hi v)
    apply D.ex
    exact escapesD F u.lo.up u.hi.up (FnV.rd (V.last A))
  have e (i) : ∃ s, Inside s ∧ P i s := by
    by_cases l : HasEscape M F (lo i) (hi i)
    · obtain ⟨g,w⟩ := l
      exact ⟨_,fnVal M g,fun _ => w⟩
    exact ⟨_,inside_const 0,fun r => (l r).elim⟩
  obtain ⟨G,r⟩ := ac P d e
  obtain ⟨c,h⟩ := pack (M:=M) (f:=row M G)
    (fun u v => (rowD (V.const G) u).call v)
  refine ⟨c,fun b hb k a g => ?_⟩
  have t := r (cp k a)
  unfold P at t
  rw [lo_cp,hi_cp] at t
  exact refute_escape (t g) (h b hb _)

theorem reverse_step (ac : SequenceChoice M) (F : M.obj)
    (game : ∀ k a, Decided M F k a) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a, LocalCap M F b k a → OuterCap M F k (S a) := by
  obtain ⟨c,h⟩ := bank ac F
  refine ⟨c,fun b hb k a d => ?_⟩
  rcases game k a with ⟨s,u,v⟩|⟨s,u,v⟩
  · exact block_gives_cover u v
  exact (h b hb k a ⟨graphOf s,by rwa [u.graph.fun_eq]⟩ d).elim

theorem refine_cap {U : Real M} {k a : N M} (v : Cap U k a) : Cap U (S k) (ev a) := by
  intro n
  rw [stretch_s,ev,stretch_add]
  exact sum_mono (v n) (v n)

theorem lower_cut (ac : SequenceChoice M) (F : M.obj) (game : ∀ k a, Decided M F k a) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a, Sb M F b k a → Delta M F k a := by
  obtain ⟨c,h⟩ := reverse_step ac F game
  refine ⟨c,fun b hb k a w => ?_⟩
  obtain ⟨t,d,l,U,p,q,v⟩ := w
  refine ⟨S t,S (ev d),?_,?_⟩
  · rw [stretch_s]
    exact evlt l
  rw [ps]
  exact h b hb _ _ ⟨U,p,q,refine_cap v⟩

def Equality (M : Model.{u}) (F : M.obj) :=
  ∃ c : Real M, ∀ b, TLe c b → ∀ k a, Sb M F b k a ↔ Delta M F k a

theorem cone_content_of_decided (ac : SequenceChoice M) (F : M.obj)
    (game : ∀ k a, Decided M F k a) : Equality M F := by
  obtain ⟨c,u⟩ := upper_cut ac F
  obtain ⟨d,v⟩ := lower_cut ac F game
  exact ⟨join c d, fun b hb k a =>
    ⟨v b ((join_r _ _).trans hb) k a, u b ((join_l _ _).trans hb) k a⟩⟩

/-- §8.11.1, arbitrary-family clause. F is the model set coding the
family by incidence, with no definability assumption on that family. -/
theorem cone_content_ad (M : Model.{u}) (ad : AD M) (F : M.obj) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a, Sb M F b k a ↔ Delta M F k a :=
  cone_content_of_decided (ad_choice ad) F (decide_ad ad F)

end IU8111
