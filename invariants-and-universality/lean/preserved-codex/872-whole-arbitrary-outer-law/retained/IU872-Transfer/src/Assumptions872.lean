import Zermelo872
import Guard872
import FirstHit872

/-!
The determinacy axiom in set notation. W is a set of plays. Each strategy
is a function graph on all legal finite positions. x and y are the two
columns of the single alternating play z. There is no strategy-extension
axiom or required response selector.
-/
namespace IU872.ZF
universe u
variable {V : Type u} {E : V → V → Prop}
namespace Ops
variable (M : Ops V)
def Stream (x : V) := M.IsFun x M.N M.N
def Determinacy := ∀ W, (∀ z, M.E z W → M.Stream z) →
  (∃ s, M.Strat false s ∧ ∀ x y z, M.Stream x → M.Stream y → M.Stream z →
    M.Flattens x y z → M.Follows false s y x → M.E z W) ∨
  (∃ s, M.Strat true s ∧ ∀ x y z, M.Stream x → M.Stream y → M.Stream z →
    M.Flattens x y z → M.Follows true s x y → ¬ M.E z W)

namespace Model
variable {M} (h : M.Model)
include h in
theorem det_flat : M.Determinacy ↔ h.FlatAD := by
  constructor
  · intro ad W hw
    rcases ad W (fun z hz => h.space_iff.mp (hw z hz)) with ⟨s,hs,f⟩|⟨s,hs,f⟩
    · exact .inl ⟨s,hs,fun x a y b z c =>
        f x y z (h.space_iff.mp a) (h.space_iff.mp b) (h.space_iff.mp c)⟩
    · exact .inr ⟨s,hs,fun x a y b z c =>
        f x y z (h.space_iff.mp a) (h.space_iff.mp b) (h.space_iff.mp c)⟩
  · intro ad W hw
    rcases ad W (fun z hz => h.space_iff.mpr (hw z hz)) with ⟨s,hs,f⟩|⟨s,hs,f⟩
    · exact .inl ⟨s,hs,fun x y z a b c =>
        f x (h.space_iff.mpr a) y (h.space_iff.mpr b) z (h.space_iff.mpr c)⟩
    · exact .inr ⟨s,hs,fun x y z a b c =>
        f x (h.space_iff.mpr a) y (h.space_iff.mpr b) z (h.space_iff.mpr c)⟩

theorem payoff_iff : M.Determinacy ↔
    ∀ p : M.El h.reals → Prop, M.Internal h.reals p → h.Wins p := by
  rw [h.det_flat]
  refine ⟨fun a _ => h.flat_internal a,?_⟩
  intro w W hw
  rcases w (fun z => M.E z.val W) ⟨W,hw,fun _ => Iff.rfl⟩ with
    ⟨s,hs,f⟩|⟨s,hs,f⟩
  · exact .inl ⟨s,hs,fun x a y b z c => f ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩⟩
  · exact .inr ⟨s,hs,fun x a y b z c => f ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩⟩

include h in
theorem sub_count {I : V} (hi : M.Sub I M.N) : M.Countable I := by
  obtain ⟨f,hf,tf⟩ := h.function I M.N (fun x y => y = x) (by zf_form)
    (fun i e => ⟨i,hi _ e,rfl,fun _ _ t => t⟩)
  exact ⟨f,hf,fun i j n a b => ((tf _ _).mp a).2.2.symm.trans ((tf _ _).mp b).2.2⟩
end Model
end Ops

/-- Combined object-theory assumptions. No ambient AD is involved. -/
structure ZFAD (E : V → V → Prop) : Prop extends SetTheory E where
  ad : toZermelo.ops.Determinacy

namespace ZFAD
variable (z : ZFAD E)
theorem rounds : z.model.AD := z.model.of_flat (z.model.det_flat.mp z.ad)
theorem choice {I : V} (hi : z.ops.Countable I) (A : V)
    (t : ∀ i, E i I → ∃ y, E y z.model.tape ∧ z.ops.App A i y) :
    ∃ c, z.ops.IsFun c I z.model.tape ∧ ∀ i y, z.ops.App c i y → z.ops.App A i y :=
  z.model.countable_real_choice z.rounds hi z.model.tape_sub A t
theorem count_all {I S U : V} (u : z.ops.Ultra S U) (hi : z.ops.Countable I)
    {p : z.ops.El S → z.ops.El I → Prop} (cp : z.ops.Family S I p)
    (t : ∀ i, z.ops.Mass S U (fun s => p s i)) :
    z.ops.Mass S U (fun s => ∀ i, p s i) :=
  z.model.count_all z.rounds u hi cp t
end ZFAD
end IU872.ZF
