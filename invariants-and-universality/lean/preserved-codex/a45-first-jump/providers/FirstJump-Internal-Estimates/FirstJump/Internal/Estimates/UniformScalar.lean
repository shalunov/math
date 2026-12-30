import FirstJump.Internal.Estimates.Scalar

/-! Prefix stability of the scalar map outside arbitrarily small clopen
loss. Compactness gives one radius on the whole strip. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
open FirstJump.Scalar.Internal
variable {X Z Y W U B : Real M} {m k ℓ n p q : N M}
open RR.Internal.Listing.Lottery.Shift

def steady (m n : N M) (X r : Real M) :=
  ∀ s Z, Agree r s n → Agree X Z n → Agree (action X r) (action Z s) m

theorem steadyD {I J : Γ → N M} {Y R : Γ → Real M} (i : Num A I) (j : Num A J)
    (y : RV A Y) (r : RV A R) : D A (fun z => steady (I z) (J z) (Y z) (R z)) := by
  unfold steady
  apply D.allR
  apply D.allR
  let s := RV.view (V.last A)
  let w := RV.view (V.last A.up)
  exact (agreeD r.up.up s.up j.up.up).imp ((agreeD y.up.up w j.up.up).imp
    (agreeD (transformD M r.up.up y.up.up) (transformD M s.up w) i.up.up))

theorem steady_swap {X Y r s : Real M} (a : Agree X Y n) (b : Agree r s n)
    (q : steady m n X r) : steady m n Y s := by
  intro t z e f i l
  exact (q s Y b a i l).symm.trans (q t z (fun j k => (b j k).trans (e j k))
    (fun j k => (a j k).trans (f j k)) i l)

theorem steady_mono (h : n ≤ k) (q : steady m n X Y) : steady m k X Y :=
  fun s z a b => q s z (a.mono h) (b.mono h)

theorem steady_loss (ad : AD M) (h : triple (1 : N M) ≤ ℓ) (u : Strip ℓ X) (m b : N M) :
    ∃ n, Thin (fun y => ¬steady m n X y) b := by
  let P := fun n y => NonDyadic (transform y X) → steady m n X y
  have d : ChoiceDef M P := by
    intro Γ A I Y i y
    apply D.imp _ (steadyD (Num.const _) i (RV.const X) y)
    let t := transformD M y (RV.const X)
    unfold NonDyadic
    apply D.allN
    let j := Num.norm (V.last A)
    let l := Num.norm (V.last A.up)
    apply D.and
    · apply D.exN
      exact (j.up.le l).and ((bitD t.up.up l).eq (Num.const 0))
    apply D.exN
    exact (j.up.le l).and ((bitD t.up.up l).eq (Num.const 1))
  have e (y) : ∃ n, P n y := by
    by_cases p : NonDyadic (transform y X)
    · obtain ⟨n,z⟩ := scalar_local p m
      exact ⟨n,fun _ => z⟩
    exact ⟨0,fun a => (p a).elim⟩
  obtain ⟨n,t⟩ := eventual_all ad d (fun l _ p q => steady_mono l (p q)) e (S b)
  obtain ⟨_,_,_,g⟩ := Scalar.Internal.marginal h u X
  obtain ⟨E,z,v⟩ := g (S b)
  have q : Thin (OpenAt E (S b)) (S b) := ⟨E,z,fun _ a => a⟩
  exact ⟨n,(t.either q).sub fun y p =>
    if j : OpenAt E (S b) y then .inr j else .inl (fun a => p (a (v y j).1))⟩

def stripThrough (ℓ n : N M) (X : Real M) :=
  ∀ i, i ≤ n → pow i ≤ S (rank X i) ⊠ ℓ ∧ pow i ≤ (pow i ∸ rank X i) ⊠ ℓ

theorem stripThroughD (ℓ : N M) : ChoiceDef M (stripThrough ℓ) := by
  intro Γ A I X i x
  unfold stripThrough
  apply D.allN
  let j := Num.norm (V.last A)
  let r := rankD x.up j
  let w := stretchD (Num.const 1) j
  exact (j.le i.up).imp ((w.le (timesD r.s (Num.const _))).and
    (w.le (timesD (w.cut r) (Num.const _))))

theorem stripThroughL (ℓ n : N M) : Local n (stripThrough ℓ n) := by
  intro x y h g i l
  rw [←rank_agree (h.mono l)]
  exact g i l

theorem steady_uniform (ad : AD M) (h : triple (1 : N M) ≤ ℓ) (m b : N M) :
    ∃ n, ∀ X, Strip ℓ X → Thin (fun y => ¬steady m n X y) b := by
  let P := fun n X => stripThrough ℓ n X → Thin (fun y => ¬steady m n X y) b
  have d : ChoiceDef M P := by
    intro Γ A I X i x
    apply D.imp (stripThroughD ℓ i x)
    apply D.exR
    let u := RV.view (V.last A)
    let y := RV.view (V.last A.up)
    apply D.and (boundD u (Num.const _))
    apply D.allR
    exact (steadyD (Num.const m) i.up.up x.up.up y).neg.imp
      (openD u.up (Num.const b) y)
  have loc (n) : Local n (P n) := by
    intro x y e g t
    exact (g (stripThroughL ℓ n y x (fun j k => (e j k).symm) t)).sub
      (fun _ v w => v (steady_swap e (fun _ _ => rfl) w))
  have up (n j) (a : n ≤ j) (x) (q : P n x) : P j x :=
    fun t => (q (fun i l => t i (ll l a))).sub (fun _ v w => v (steady_mono a w))
  have cover (x) : ∃ n, P n x := by
    by_cases u : Strip ℓ x
    · obtain ⟨n,v⟩ := steady_loss ad h u m b
      exact ⟨n,fun _ => v⟩
    apply Classical.byContradiction
    intro g
    exact u fun i => Classical.byContradiction fun w =>
      g ⟨i,fun t => (w (t i (refl _))).elim⟩
  obtain ⟨n,e⟩ := RR.Internal.bounded_stage d loc up cover
  exact ⟨n,fun x y => e x (fun i _ => y i)⟩

end FirstJump.Internal.Estimates
