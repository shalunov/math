import IU891UniformClient
import IU891RandomMeet

/-! Nonemptiness at every internal terminal length. At a measure
coordinate the normalization cut is positive at 0/1. At a category
coordinate use the checked internal meager-set avoidance theorem. -/
open IU823FO (Model N S)
open IU862.Native.Bridge (bits encode)
open IU.SmallTests
noncomputable section
namespace IU891.Timed.RandomBank
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5400
variable {M : Model.{u}} {P A T b q x : M.obj} {i n : N M}

theorem outside_small (tag : EmptySet q ∨ Probability q (bits M) M.omega)
    (small : Small q b (bits M) M.omega) :
    ∃ y, M.mem y (bits M) ∧ ¬ M.mem y b := by
  rcases small with ⟨_,meager⟩ | ⟨ne,nu⟩
  · obtain ⟨z,away,_⟩ := outside_three meager meager meager
    exact ⟨encode z,bit_mem z,away⟩
  have prob := tag.resolve_left ne
  by_contra all
  have eq : b = bits M := M.ext _ _ fun y =>
    ⟨nu.1 y,fun yc => Classical.byContradiction fun out => all ⟨y,yc,out⟩⟩
  subst b
  have full : BorelSet (bits M) (bits M) M.omega :=
    ⟨fun _ h => h,fun _ h => h.1.2.1⟩
  have zero := (full.outerNull_iff (zf M) (omega M) prob).mp nu
  obtain ⟨_,_,_,_,_,normal,_⟩ := id prob
  have lt : M.mem (0 : N M).v (S (0 : N M)).v := IU823FO.next 0
  exact IU892Transfer.null_avoid prob zero
    (normal _ _ ⟨(0 : N M).ok,(S (0 : N M)).ok,_,lt⟩ lt)

theorem next_node (pref : Prefix P n.v (bits M) M.omega)
    (hx : MapTo x i.v (bits M)) (step : Step P T x i.v (bits M) M.omega) :
    ∃ z, MapTo z (S i).v (bits M) ∧ M.mem z T := by
  obtain ⟨q,b,g,miss,small⟩ := step
  obtain ⟨y,hc,away⟩ := outside_small (pref.2.2 i.v q g) small
  have tip : ∃ z, Child z x i.v y (bits M) ∧ M.mem z T :=
    Classical.byContradiction fun h => away ((miss y).mpr ⟨hc,h⟩)
  obtain ⟨z,hz,zt⟩ := tip
  exact ⟨z,(Uniform.child_data hx hz).1,zt⟩

theorem leaf (pref : Prefix P n.v (bits M) M.omega)
    (large : Large P n.v A (bits M) M.omega) :
    ∃ x, MapTo x n.v (bits M) ∧ M.mem x A := by
  obtain ⟨T,tower,⟨z,hz,zt⟩,ends⟩ := large
  let R := fun v : Env M.obj => Sub (v arg) (v (IU.SmallTests.param n.v)) →
    ∃ x, MapTo x (v arg) (v (IU.SmallTests.param (bits M))) ∧ x ∈ₘ v (IU.SmallTests.param T)
  have dr : D R := by
    unfold R
    apply D.imp; apply D.sub; apply D.ex; apply D.conj; apply D.MapTo; apply D.atom
  have base (e : M.obj) (he : EmptySet e) : R (plug e) := by
    intro _
    have eq : e = z := (empty_eq M he).trans (empty_eq M hz).symm
    subst e
    exact ⟨z,hz.map _,zt⟩
  have step (a b : M.obj) (ha : a ∈ₘ M.omega) (s : Succ b a)
      (ih : R (plug a)) : R (plug b) := by
    change Sub b n.v → ∃ x, MapTo x b (bits M) ∧ M.mem x T
    intro sub
    have lt := sub a ((s a).mpr (.inr rfl))
    obtain ⟨x,hx,xt⟩ := ih (fun p hp => sub p ((s p).mpr (.inl hp)))
    let i : N M := ⟨a,ha⟩
    have eq : b = (S i).v := succ_eq M s
    rw [eq]
    exact next_node (i:=i) pref hx ((tower a x lt hx).mp xt)
  obtain ⟨x,hx,h⟩ := (omega M).induct (zf M) R dr base step n.v n.ok (fun _ u => u)
  exact ⟨x,hx,(ends x hx).mp h⟩

end IU891.Timed.RandomBank
