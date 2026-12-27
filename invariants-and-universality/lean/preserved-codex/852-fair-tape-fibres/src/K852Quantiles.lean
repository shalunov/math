import K852Tails
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

/-- Coordinates indexed by internal naturals, uniformly definable. -/
def Observable (M : Model.{u}) (F : Real M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → FnV A (fun t => F (x t))

/-- One extra bit of slack makes the upper bound strictly less than
2^(-n-1). Thin uses the exact open-cover finite-level cost. -/
def Threshold (F : Real M → Fn M) (n m : N M) :=
  Thin (fun a => m < F a n) (S (S n))
def Quantiles (F : Real M → Fn M) (h : Fn M) :=
  ∀ n, Machine.Smallest (Threshold F n) (h n)

variable {F : Real M → Fn M} {h : Fn M}
theorem thresholdD (d : Observable M F) : SeqDef M (Threshold F) := by
  intro Γ A i j u v
  apply D.exR
  let E := RV.view (V.last A)
  apply D.and (boundD E u.s.s.up)
  apply allR
  let a := RV.view (V.last A.up)
  exact (v.up.up.lt ((d a).call u.up.up)).imp (openD E.up u.s.s.up.up a)

theorem least_quantiles (ad : AD M) (d : Observable M F) :
    ∃ h, Inside h ∧ Quantiles F h := by
  let h := fun n => minim (Threshold F n)
  refine ⟨h,graph_exists ?_,fun n => ?_⟩
  · exact minD (P:=fun a => Threshold F (asN M a))
      (thresholdD d (Num.norm (V.root M)).up (Num.norm (V.last _)))
  · exact min_spec (SeqDef.row (thresholdD d) n)
      (small_tail (f:=fun a => F a n) ad (fun x => (d x).call (Num.const _)) _)

/-- The entire union from k onwards costs at most 2^(-k), on
one and the same internal fair space. -/
theorem exceedance_sum (ad : AD M) (d : Observable M F) (r : Inside h)
    (q : Quantiles F h) (k : N M) :
    Thin (fun a => ∃ n, k ≤ n ∧ h n < F a n) k := by
  let T := fun i a => h (plus k i) < F a (plus k i)
  have dt : ChoiceDef M T := by
    intro Γ A i x t v
    let n := (Num.const k).add t
    exact ((FnV.fixed r).call n).lt ((d v).call n)
  have cost (i) : Thin (T i) (plus k (S i)) := by
    rw [ps]
    exact thin_lower (q (plus k i)).1 (le_of_lt (next _))
  apply (thin_sum ad dt cost).sub
  rintro a ⟨n,l,u⟩
  obtain ⟨i,rfl⟩ := apart l
  exact ⟨i,u⟩

theorem bad_thin (ad : AD M) (d : Observable M F) (r : Inside h)
    (q : Quantiles F h) (k : N M) :
    Thin (fun a => ¬EventuallyLE (F a) h) k := by
  apply (exceedance_sum ad d r q k).sub
  intro a p
  apply Classical.byContradiction
  exact fun z => p ⟨k,fun n l => (total _ _).resolve_right (fun c => z ⟨n,l,c⟩)⟩

/-- Turn all dyadic budgets into one actual null certificate. -/
theorem null_code (ad : AD M) {P : Real M → Prop} (d : Region M P)
    (h : ∀ k, Thin P k) : ∃ B : Real M, Small B ∧ ∀ x, P x → AllOpen B x := by
  obtain ⟨H,u⟩ := real_choice (P:=fun i => Cost P i) ad
    (fun a v => costD (F:=fun _ => P) (fun _ x => d x) a a v) h
  let n := Num.norm (V.root M)
  obtain ⟨B,e⟩ := mark_set (fun i => Mark (entry M H i) i)
    (markD (entryD (V.const _) n.lo) n.lo n.hi)
  refine ⟨B,(small_iff _).mpr ?_,fun x p i => ?_⟩
  · intro i j
    have t : Hit B i j = Hit (entry M H i) i j := by funext w; simp only [Hit,e]
    rw [charge,t]
    exact (bound_iff _ _).mp (u i).1 j
  · obtain ⟨w,t,c⟩ := (u i).2 x p
    exact ⟨w,(e _ _).mpr t,c⟩

theorem eventualD {t u : Γ → Fn M} (a : FnV A t) (b : FnV A u) :
    D A (fun v => EventuallyLE (t v) (u v)) := by
  apply D.exN
  apply D.allN
  let n := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le n).imp
    ((a.up.up.call n).le (b.up.up.call n))
end IU852FO
