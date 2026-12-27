import D8111Uniform

/-! Localization of the existing extinction argument at an arbitrary internal branch. -/
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8111DC.LN
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}
variable {r : Real M} {q w n : N M} {p : Plays M} {f : Fn M}

theorem isolated_is_given (u : Inside f) (t : ∀ j, stageAt r (addr p) q (tab j f))
    (h : Isolated r (addr p) q (tab n f)) :
    isolatedBranch r (addr p) q (tab n f) = f := by
  funext i
  obtain ⟨d,l,k⟩ := selected_spec h i
  let m := plus n (S i)
  have a : Pre (tab n f) (tab m f) := pre_tab u (leP _ _)
  have e : i < lo (tab m f) := by rw [lo_tab]; exact Sle.mp (leQ _ _)
  have z := own_tab u m i e
  unfold isolatedBranch
  rcases compatible d a (fun s => h.1 ⟨_,_,s,k,t m⟩) with g|g
  · exact (g.2 i l).trans z
  exact (g.2 i e).symm.trans z

theorem every_branch (h : Thin r) (u : Inside f) (b : Branch r (addr p) f) :
    ∃ q w, Isolated r (addr p) q w ∧ isolatedBranch r (addr p) q w = f := by
  apply not_not.mp
  intro missing
  have good (q : N M) : ∀ n, survives r (addr p) q (tab n f) := by
    apply (uniform_bound h).induct
      (P:=fun q => ∀ n, survives r (addr p) q (tab n f)) _ _ q
    · unfold Internal
      apply D.allN
      let n := Num.norm (V.last (base M))
      exact survivesD (RV.const _) (V.const _) (Num.norm (V.root M)).up (n.tab (FnV.fixed u))
    intro a ih n
    have t (j) : stageAt r (addr p) a (tab j f) :=
      ⟨b j,fun i e => ih i e j⟩
    apply survive_step
    refine ⟨t n,not_not.mp fun ns => ?_⟩
    have l : Isolated r (addr p) a (tab n f) := by
      refine ⟨ns,fun i => ?_⟩
      let m := plus n (S i)
      exact ⟨tab m f,pre_tab u (leP _ _),by rw [lo_tab]; exact Sle.mp (leQ _ _),t m⟩
    exact missing ⟨a,tab n f,l,isolated_is_given u t l⟩
  exact extinction h p (by simpa only [empty_tab u] using good (startState M) 0)

theorem branch_iff_listed (h : Thin r) :
    (Inside f ∧ Branch r (addr p) f) ↔
      ∃ q w, Isolated r (addr p) q w ∧ isolatedBranch r (addr p) q w = f := by
  constructor
  · exact fun a => every_branch h a.1 a.2
  rintro ⟨_,_,d,rfl⟩
  exact on_isolated d

end IU8111DC.LN
