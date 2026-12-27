import D8111Lift

/-! From the outer real payoff code itself, construct its literal
inner payoff. The descent of well-foundedness uses common omega.
The transfer of winning strategies uses the counterplay rank proof. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {I : Model.{u}}
namespace Inclusion
variable (E : Inclusion I M)


theorem downward (r : Real I) (h : Well (E.real r)) : Well r := by
  intro X d w
  have e (i : N M) (a : ∀ k, active (tag (E.real r) i) k →
      M.mem (child i k).v (E.map X)) : M.mem i.v (E.map X) := by
    obtain ⟨j,rfl⟩ := E.onto i
    apply (E.mem _ _).mpr
    apply d j
    intro t k
    have v : active (tag (E.real r) (E.num j)) (E.num t) := by
      simpa only [active,← E.tag_eq,← E.lo_eq,← E.zero,← E.one,E.eqN] using k
    have u := a _ v
    rw [← E.child_eq] at u
    exact (E.mem _ _).mp u
  exact (E.mem _ _).mp (h (E.map X) e (E.num w))

end Inclusion

def IsPayoff (M : Model.{u}) (U : M.obj) :=
  ∀ z, M.mem z U → ∃ p q, pairPlay (M:=M) p q z
theorem code_payoff {r : Real M} (h : Well r) :
    ∃ U : M.obj, IsPayoff M U ∧ IU8111DC.Reads r (WinSet M U) := by
  let P := fun p q : Fn M => eval (playBasis M) r (M.ordered (graphOf p) (graphOf q))
  have d : PayDef M P :=
    fun a b => evalD (playBasis M) (RV.const r) ((FnV.rd a).graph.ord (FnV.rd b).graph)
  obtain ⟨U,u,t⟩ := payoff d
  exact ⟨U,u,h,fun p => t _ _ p.1.2 p.2.2⟩

namespace Inclusion
variable (E : Inclusion I M)
theorem inner_game {r : Real I} {W : M.obj}
    (b : IU8111DC.Reads (E.real r) (WinSet M W)) :
    ∃ U : I.obj, IsPayoff I U ∧ IU8111DC.Reads r (WinSet I U) ∧
    ∀ side, Wins I U side → Wins M W side := by
  obtain ⟨U,u,d⟩ := code_payoff (E.downward r b.1)
  exact ⟨U,u,d,fun side => lift_strategy (E:=E) ⟨r,d,b⟩ side⟩
end Inclusion
end IU8111DC
