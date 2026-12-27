import IU222InternalLaw
import IU221Coordinates
/- An internal positive closed subset for every definable nonnull event.
Apply the AD piece theorem to a relation whose first output bit detects the
complement of the event. On each closed selection piece the event is closed.
The discarded residual and countable unions are handled by internal covers. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Dyadic
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
variable {I J U e : M.obj}

def Vanishes (P : Real M → Prop) := ∀ k, Thin P k

theorem inner (ad : AD M) {P : Real M → Prop} (d : Region M P)
    (h : ¬Vanishes P) :
    ∃ (W : Real M) (b : N M), Large W b ∧ ∀ x, ¬ OpenAt W 0 x → P x := by
  let T := fun z => ∃ x y : Real M, z = M.ordered x.v y.v ∧ (bit y 0 = 1 ↔ ¬P x)
  have dt : D (base M) T := by
    apply D.exR; apply D.exR
    let x := RV.view (V.last (base M))
    let y := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (x.up.v.ord y.v)).and
      (((bitD y (Num.const _)).eq (Num.const _)).iff (d x.up).neg)
  obtain ⟨R,r⟩ := sep (M.power (M.power (M.power M.omega))) dt
  have iffR (x y : Real M) : Rel R x y ↔ (bit y 0 = 1 ↔ ¬P x) := by
    rw [Rel,r]
    constructor
    · rintro ⟨_,u,v,e,a⟩
      obtain ⟨g,f⟩ := op_inj (M:=M) e
      rwa [Real.ext g,Real.ext f]
    exact fun a => ⟨pair_bound ((M.power_spec _ _).mpr x.sub)
      ((M.power_spec _ _).mpr y.sub),x,y,rfl,a⟩
  have tot : Total M R := by
    intro x
    by_cases p : P x
    · refine ⟨⟨M.empty,fun z u => (M.empty_spec _ u).elim⟩,(iffR _ _).mpr ?_⟩
      rw [bit_one]
      exact iff_of_false (M.empty_spec _) (not_not.mpr p)
    · refine ⟨⟨M.omega,fun _ u => u⟩,(iffR _ _).mpr ?_⟩
      rw [bit_one]
      exact iff_of_true (0:N M).ok p
  obtain ⟨G,g⟩ := best_pieces ad R
  apply byContradiction
  intro no
  apply h
  intro k
  let F := fun (i : N M) (x : Real M) => P x ∧ ¬Env M G i x
  have small (i b) : Thin (F i) b := by
    obtain ⟨C,c⟩ := (g i).1
    obtain ⟨W,w⟩ := solo_open (P:=fun x => Env M G i x ∨ OpenAt C 0 x)
      (fun z => (openR _ _ z).or (openR _ _ z)) ((openO _ _).either (openO _ _))
    have t (x) : ¬OpenAt W 0 x ↔ F i x := by
      rw [w]
      by_cases a : Env M G i x
      · simp [F,a]
      obtain ⟨y,v,u⟩ := c x a
      rw [← u 0,(iffR _ _).mp v]
      simp [F,a]
    have q : Thin (fun x => ¬OpenAt W 0 x) b :=
      byContradiction (fun z => no ⟨W,b,(large_iff _ _).mpr z,fun x p => ((t x).mp p).1⟩)
    exact q.sub (fun x => (t x).mpr)
  have fd : ChoiceDef M F := fun i x => (d x).and (envD G i x).neg
  apply ((thin_residual ad tot g (S k)).either (thin_sum ad fd (fun i => small i _))).sub
  intro x p
  by_cases q : Residual M G x
  · exact .inl q
  obtain ⟨i,a⟩ := not_forall.mp q
  exact .inr ⟨i,p,a⟩

end IU222FO.Dyadic
