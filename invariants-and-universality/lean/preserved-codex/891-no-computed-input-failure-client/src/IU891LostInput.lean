import IU891Gates
import IU881Limit
import IU862NativeUniqueness

/-! Extract one bad section on the original ordered prefix. The row
    index ranges over the model's own omega, including all positions
    of an internally finite list. -/
open IU823FO IU881
open IU882 (Big)
noncomputable section
namespace IU891.Ordered
universe u
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200
variable {M : Model.{u}} {W T : Word M} {F t : M.obj} {j : N M}

/-- The row is present and is computed by the section on a fair set. -/
def sectionComputes (W T : Word M) (F : M.obj) (j : N M) (t : M.obj)
    (n : N M) (p : M.obj) :=
  let k := randIndex W T F j t
  M.mem n.v (W.rows k) ∧ Fair M (fun z =>
    let x := vector M (W.rows k) (read M W.params k.v) z
    below M (read M x n.v) (read M (randSection W T F j t p) x))

theorem sectionComputes_definable (W T : Word M) (F : M.obj) (j : N M) (t : M.obj) :
    IU862.Native.EnumDef M (sectionComputes W T F j t) := by
  intro Γ A n p hn hp
  let k := randIndex W T F j t
  apply D.and (hn.v.mem (V.const (W.rows k)))
  apply fairD
  intro Δ B l z e hz
  have x := vectorV (W.rows k) (read M W.params k.v) hz
  exact belowD (x.rd (hn.v.pull e)) ((randSectionV W T F j t (hp.pull e)).rd x)

/-- Decide the row tests separately, then use internal countable
    completeness to obtain a single prefix event avoiding all of them. -/
theorem avoids_computed_rows (ad : AD M)
    (tag : M.mem (randIndex W T F j t).v W.tags)
    (none : ∀ s, M.mem s (W.rows (randIndex W T F j t)) → ¬ ComputesRow W T F j t s) :
    Big M (wordLaw W.w (randIndex W T F j t)) (fun p =>
      ∀ n, ¬ sectionComputes W T F j t n p) := by
  let k := randIndex W T F j t
  have hk : k < W.n := W.tagged _ tag
  have u := wordUltra (valid_le W.valid (le_of_lt hk))
  have d : IU862.Native.EnumDef M (sectionComputes W T F j t) := sectionComputes_definable W T F j t
  apply IU862.Native.Iteration.countable_union_avoid u (IU862.Native.no_free_omega_of_ad ad) d
  intro n
  by_cases hn : M.mem n.v (W.rows k)
  · apply (u.decide (d (Num.const n) (V.root M))).resolve_left
    exact fun h => none n.v hn (u.mono h (fun _ _ a => a.2))
  exact u.all fun _ _ hit => hn hit.1

/-- Freeze a typed, diffuse section at one prefix where every present
    row fails. Only the tag and the last two witness clauses are needed. -/
theorem lostRow_of_noComputedInput (ad : AD M) (h : NoComputedInput W T F) :
    IU881.Shift.lostRow M := by
  obtain ⟨j,t,_,tag,_,big,none⟩ := h
  let k := randIndex W T F j t
  have hk : k < W.n := W.tagged _ tag
  have param := (W.random k hk tag).parameters
  have u := wordUltra (valid_le W.valid (le_of_lt hk))
  have avoid := avoids_computed_rows (W:=W) (T:=T) (F:=F) (j:=j) (t:=t) ad tag none
  obtain ⟨p,_,⟨typed,diffuse⟩,miss⟩ :=
    u.witness (u.combine big avoid (fun _ _ a b => And.intro a b))
  refine ⟨W.rows k,read M W.params k.v,randSection W T F j t p,param,typed,?_,?_⟩
  · intro d constant
    obtain ⟨_,eq,ne⟩ := IU881.Freeze.realize (constant.inter (diffuse d))
    exact ne eq
  · intro i hi fair
    exact miss ⟨i,IU881.Shift.index_nat param i hi⟩ ⟨hi,fair⟩

end IU891.Ordered
