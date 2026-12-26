import IU632Model
import IU632Columns

namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU16410
universe u
variable {M : Model.{u}}

/-- Each column contains a position beyond either of two internal cutoffs. -/
private theorem cofinal {p : M.obj} (hp : Graph (fun j : N M => hi (lo j)) p)
    (i m n : M.obj) (hi' : M.mem i M.omega) (hm : M.mem m M.omega)
    (hn : M.mem n M.omega) :
    ∃ j, M.mem j M.omega ∧ ¬ M.mem j m ∧ ¬ M.mem j n ∧ app M.mem p j i := by
  let a : N M := ⟨m, hm⟩
  let b : N M := ⟨i, hi'⟩
  let c : N M := ⟨n, hn⟩
  let j := cp (cp a b) c
  refine ⟨j.v, j.ok, nlt (ll (cpL a b) (cpL _ c)), nlt (cpR (cp a b) c),
    (app_iff M _ _ _).mpr ((hp _).mpr ⟨j, ?_⟩)⟩
  simp only [j, lo_cp, hi_cp, b]

/-- Decode eventual ones in disjoint columns without selecting representatives. -/
theorem q_to_c (M : Model.{u}) :
    Onto (M:=M) (quot M) (fun x => M.mem x (cantor M)) := by
  obtain ⟨p, hp⟩ := graph_exists (t:=fun j : N M => hi (lo j)) (by fd)
  let spec := fun a b => ∀ i, M.mem i b ↔ M.mem i M.omega ∧ readBit M.mem M.omega p a i
  let d := fun a => pick M.empty (spec a)
  have hd (a) : spec a (d a) := by
    obtain ⟨b, hb⟩ := sep M.omega (M:=M) (p:=readBit M.mem M.omega p a)
      (by unfold readBit; simp only [app_iff]; fo)
    have e : d a = b := pick_spec (p:=spec a) hb
      (fun z hz => M.ext _ _ fun i => (hz i).trans (hb i).symm)
    exact e.symm ▸ hb
  have vd : V (base M) d := by
    apply V.pick (r:=spec) (V.const _)
    simp only [spec, readBit, app_iff]
    fo
  obtain ⟨f, hf, hfd⟩ := graph_exists_on (quot M) (B:=fun x => M.mem x (cantor M)) vd
    (fun a _ => (M.power_spec _ _).mpr fun i h => ((hd a i).mp h).1)
  refine ⟨f, hf, ?_⟩
  intro r hr
  obtain ⟨s, hs⟩ := sep (M:=M) M.omega
    (p:=fun j => M.mem (hi (lo (asN M j))).v r) (by fd)
  let x : Real M := ⟨s, fun j hj => ((hs j).mp hj).1⟩
  have code (i j) (_ : M.mem i M.omega) (_ : M.mem j M.omega)
      (h : app M.mem p j i) : M.mem j s ↔ M.mem i r := by
    obtain ⟨k, he⟩ := (hp _).mp ((app_iff M _ _ _).mp h)
    obtain ⟨rfl, rfl⟩ := op_inj (M:=M) he
    rw [hs, asN_v, and_iff_right k.ok]
  have hx : M.mem x.v (cls x) := (mem_cls x _).mpr
    ⟨(M.power_spec _ _).mpr x.sub, M.empty, M.infinity.1.1, fun _ _ _ => Iff.rfl⟩
  have hc := columns M.mem (cofinal hp) code hx
    (fun y hy => ((mem_cls x y).mp hy).2)
  have e : d (cls x) = r := by
    apply M.ext
    intro i
    refine (hd _ i).trans ⟨fun h => (hc i h.1).mp h.2, fun h => ?_⟩
    have hi' := (M.power_spec _ _).mp hr i h
    exact ⟨hi', (hc i hi').mpr h⟩
  have ha := (mem_quot M _).mpr ⟨x, rfl⟩
  exact ⟨cls x, ha, e ▸ hfd _ ha⟩

end InvariantsUniversality.Chapter6.InternalJ
