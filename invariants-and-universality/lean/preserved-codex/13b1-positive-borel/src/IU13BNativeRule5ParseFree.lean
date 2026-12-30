import IU13BNativeRule5ParseStock

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 42000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/- The two unbounded root decoders are the literal expressions
sharpRootRead and sharpChildRead of SharpCodeEdges. -/
def rootOperand (V : ZFCModel.{0}) (c t a : V.obj) :=
  ∃ e k i g, g = V.ordered e k ∧ c = V.ordered g i ∧ Frame.edge V e t i a
def rootChild (V : ZFCModel.{0}) (c t d : V.obj) :=
  ∃ e k i j g, g = V.ordered e k ∧ c = V.ordered g i ∧ d = V.ordered g j ∧ Frame.edge V e t i j

/-- Propagate free slots through the actual parser addresses. A binder
discharges zero and shifts the remaining reads down one place. -/
def freeStep (V : ZFCModel.{0}) (Ω Five Six Seven Raw Var F c j : V.obj) :=
  (∃ t, V.mem t Five ∧ ∃ a, V.mem a Ω ∧ rootOperand V c t a ∧ V.atPair Var a j) ∨
  (∃ d, V.mem d Raw ∧ (rootChild V c Five d ∨ rootChild V c Six d) ∧ V.atPair F d j) ∨
  (∃ d, V.mem d Raw ∧ ∃ n, V.mem n Ω ∧ rootChild V c Seven d ∧ n = V.succ j ∧ V.atPair F d n)

def RawFree (V : ZFCModel.{0}) (Raw Var F : V.obj) :=
  V.Rel Raw V.omega F
    (freeStep V V.omega (Frame.tag V 5) (Frame.tag V 6) (Frame.tag V 7) Raw Var F)

variable {Ω Five Six Seven Raw Var F G : V.obj}

theorem free_step_mono {c j : V.obj} (sub : V.sub F G)
    (h : freeStep V Ω Five Six Seven Raw Var F c j) :
    freeStep V Ω Five Six Seven Raw Var G c j := by
  rcases h with a|⟨d,dr,k,r⟩|⟨d,dr,n,nw,k,e,r⟩
  · exact .inl a
  · exact .inr (.inl ⟨d,dr,k,sub _ r⟩)
  · exact .inr (.inr ⟨d,dr,n,nw,k,e,sub _ r⟩)

private theorem free_series (V : ZFCModel.{0}) (Ω Five Six Seven Raw Var : V.obj) :
    ∃ F, V.Rel Raw Ω F (freeStep V Ω Five Six Seven Raw Var F) := by
  let step := freeStep V Ω Five Six Seven Raw Var
  let closed := fun G => ∀ c j, V.mem c Raw → V.mem j Ω → step G c j → V.atPair G c j
  let args := push Ω (push Five (push Six (push Seven (push Raw (V.env Var)))))
  obtain ⟨F,r⟩ := V.relate Raw Ω args (fun s => ∀ G,
    (∀ c j, V.mem c (s 6) → V.mem j (s 2) →
      freeStep V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) G c j → V.atPair G c j) →
      V.atPair G (s 0) (s 1))
    (by unfold freeStep rootOperand rootChild Frame.edge; sets16410)
  change V.Rel Raw Ω F (fun c j => ∀ G, closed G → V.atPair G c j) at r
  have least (G) (gc : closed G) : V.sub F G := by
    intro x xf
    obtain ⟨c,j,cr,jw,rfl⟩ := r.1 _ xf
    exact (r.2 _ _ cr jw).mp xf G gc
  have fc : closed F := fun _ _ cr jw hit =>
    (r.2 _ _ cr jw).mpr fun G gc => gc _ _ cr jw (free_step_mono (least G gc) hit)
  obtain ⟨B,b⟩ := V.relate Raw Ω (push F args)
    (fun s => freeStep V (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 2) (s 0) (s 1))
    (by unfold freeStep rootOperand rootChild Frame.edge; sets16410)
  change V.Rel Raw Ω B (step F) at b
  have bf : V.sub B F := by
    intro x xb
    obtain ⟨c,j,cr,jw,rfl⟩ := b.1 _ xb
    exact fc _ _ cr jw ((b.2 _ _ cr jw).mp xb)
  have bc : closed B :=
    fun _ _ cr jw hit => (b.2 _ _ cr jw).mpr (free_step_mono bf hit)
  exact ⟨F,r.1,fun c j cr jw =>
    ⟨fun cf => (b.2 _ _ cr jw).mp (least _ bc _ cf),fc _ _ cr jw⟩⟩

/-- The least closed set of code-index pairs exists by Separation.
The positive recursion above is its exact equation. -/
theorem raw_free_exists (V : ZFCModel.{0}) (Raw Var : V.obj) :
    ∃ F, RawFree V Raw Var F :=
  free_series V V.omega (Frame.tag V 5) (Frame.tag V 6) (Frame.tag V 7) Raw Var

end IU13B1.RankClock.Rule5.Scope
