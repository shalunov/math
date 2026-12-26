import IU632Printed

/-! At arity three the single graph on the three indicated index ranges
suffices, with a common covering condition on every full subset. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO
universe u

def ThreeDom (M : Model.{u}) (B p : M.obj) :=
  let three : N M := S (S 1)
  let six := S (S (S three))
  ∃ j y, sub M.mem y B ∧
    ((Equinumerous M (1 : N M).v y ∧ M.mem j three.v) ∨
     (Equinumerous M (S (1 : N M)).v y ∧ M.mem j six.v) ∨
     (Equinumerous M three.v y ∧ M.mem j six.v)) ∧ p = M.ordered j y

def ThreeListed (M : Model.{u}) (κ : M.obj) :=
  ∃ g, graph M.mem g (ThreeDom M κ) (fun α => M.mem α κ) ∧
    ∀ B, full M.mem B κ → ∀ α, M.mem α κ →
      ∃ p, ThreeDom M B p ∧ app M.mem g p α

theorem three_dom (M : Model.{u}) (B : M.obj) :
    GDom (S (S (1 : N M))) B = ThreeDom M B := by
  obtain ⟨one,two,three⟩ := ways_three M
  funext p
  apply propext
  constructor
  · rintro ⟨j,y,h,⟨k,hk,e,a⟩,rfl⟩
    refine ⟨j,y,h,?_,rfl⟩
    rcases hk with rfl|q|q
    · exact .inr (.inr ⟨e,three ▸ a⟩)
    · obtain rfl : k = S 1 := injS q
      exact .inr (.inl ⟨e,two ▸ a⟩)
    · obtain rfl : k = 1 := injS (injS q)
      exact .inl ⟨e,one ▸ a⟩
  · rintro ⟨j,y,h,u,rfl⟩
    refine ⟨j,y,h,?_,rfl⟩
    rcases u with ⟨e,a⟩|⟨e,a⟩|⟨e,a⟩
    · exact ⟨1,.inr (.inr rfl),e,one.symm ▸ a⟩
    · exact ⟨S 1,.inr (.inl rfl),e,two.symm ▸ a⟩
    · exact ⟨S (S 1),.inl rfl,e,three.symm ▸ a⟩

theorem no_fdom_three (M : Model.{u}) (B p : M.obj) :
    ¬ FDom (S (S (1 : N M))) B p := by
  rintro ⟨_,_,_,_,⟨_,h,l,_⟩,_⟩
  exact nlt l (ss.mpr (ss.mpr (ss.mpr h)))

theorem three_iff (M : Model.{u}) (κ : M.obj) :
    Listed (S (S 1)) κ ↔ ThreeListed M κ := by
  simp only [Listed,ThreeListed,three_dom]
  constructor
  · rintro ⟨_,g,_,hg,hit⟩
    refine ⟨g,hg,fun B hb α hα => ?_⟩
    exact (hit B hb α hα).resolve_left (fun ⟨p,hp,_⟩ => no_fdom_three M B p hp)
  · rintro ⟨g,hg,hit⟩
    exact ⟨M.empty,g,⟨fun p hp => (M.empty_spec p hp).elim,
      fun p hp => (no_fdom_three M κ p hp).elim⟩,hg,fun B hb α hα => .inr (hit B hb α hα)⟩

end InvariantsUniversality.Chapter6.InternalJ
