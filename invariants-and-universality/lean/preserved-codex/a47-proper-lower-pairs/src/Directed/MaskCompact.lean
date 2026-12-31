import Directed.MaskReadout
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

/-- Compactness in two internal Cantor variables. -/
theorem pair_compact {P : N M → Real M → Real M → Prop}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} {x y : Γ → Real M},
      Num A n → RV A x → RV A y → IU823FO.D A (fun a => P (n a) (x a) (y a)))
    (l : ∀ n a b x y, Agree a x n → Agree b y n → P n a b → P n x y)
    (m : ∀ i j, i ≤ j → ∀ x y, P i x y → P j x y)
    (v : ∀ x y, ∃ n, P n x y) :
    ∃ n, ∀ x y, P n x y := by
  let Q := fun n z => ∃ i, ev i ≤ n ∧ P i (fstTape z) (sndTape z)
  have q : ChoiceDef M Q := by
    intro Γ A i x n a
    apply IU823FO.D.exN
    let j := Num.norm (V.last A)
    exact ((j.add j).le n.up).and (d j (fstD a.up) (sndD a.up))
  have c (n) : Local n (Q n) := by
    intro x y h r
    obtain ⟨i,u,t⟩ := r
    obtain ⟨a,b,rfl⟩ := weave_surj false x
    obtain ⟨s,z,rfl⟩ := weave_surj false y
    obtain ⟨h₁,h₂⟩ := weave_parts (h.mono u)
    refine ⟨i,u,?_⟩
    change P i (fstTape (join a b)) (sndTape (join a b)) at t
    change P i (fstTape (join s z)) (sndTape (join s z))
    rw [fst_join,snd_join] at t ⊢
    exact l _ _ _ _ _ h₁ h₂ t
  have h (i j) (b : i ≤ j) (x) : Q i x → Q j x := by
    rintro ⟨k,a,z⟩
    exact ⟨k,ll a b,z⟩
  have y x : ∃ n, Q n x := by
    obtain ⟨i,w⟩ := v (fstTape x) (sndTape x)
    exact ⟨_,i,refl _,w⟩
  obtain ⟨n,r⟩ := bounded_stage q c h y
  refine ⟨n,fun x y => ?_⟩
  obtain ⟨i,b,a⟩ := r (join x y)
  rw [fst_join,snd_join] at a
  exact m _ _ (ll (leP _ _) b) _ _ a

/-- Two inputs agree at all the source locations needed by the
finite instruction table, or finite evidence separates their outputs. -/
def separate (U : Real M) (b : N M) (C : Real M) (i j t n : N M) (x y : Real M) :=
  stage U b n x ∨ stage U b n y ∨
  (t ≤ n ∧ i = j ∧ Agree x y t) ∨
  ∃ a, a < n ∧ ∃ p q, p ≠ q ∧ stage C (cp i (cp a p)) n x ∧
    stage C (cp j (cp a q)) n y

theorem separateD (U : Real M) (b : N M) (C : Real M) (i j t : N M)
    (n : Num A p) (a : RV A x) (h : RV A y) :
    IU823FO.D A (fun w => separate U b C i j t (p w) (x w) (y w)) := by
  apply IU823FO.D.or (stageD (RV.const U) (Num.const b) n a)
  apply IU823FO.D.or (stageD (RV.const U) (Num.const b) n h)
  apply IU823FO.D.or (((Num.const t).le n).and
    (((Num.const i).eq (Num.const j)).and (agreeD a h (Num.const _))))
  apply IU823FO.D.exN
  let r := Num.norm (V.last A)
  apply IU823FO.D.and (r.lt n.up)
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let e := (Num.norm (V.last A.up)).up
  let f := Num.norm (V.last A.up.up)
  exact (e.eq f).neg.and
    ((stageD (RV.const C) ((Num.const i).cp (r.up.up.cp e)) n.up.up.up a.up.up.up).and
    (stageD (RV.const C) ((Num.const j).cp (r.up.up.cp f)) n.up.up.up h.up.up.up))

theorem separate_local (U : Real M) (b : N M) (C : Real M) (i j t n : N M)
    (x y u v : Real M) (a : Agree x u n) (c : Agree y v n) :
    separate U b C i j t n x y → separate U b C i j t n u v := by
  rintro (l|l|⟨w,d,h⟩|⟨e,f,p,q,g,h,z⟩)
  · exact .inl (stageL _ _ _ _ _ a l)
  · exact .inr (.inl (stageL _ _ _ _ _ c l))
  · exact .inr (.inr (.inl ⟨w,d,fun k r =>
      ((a.mono w) k r).symm.trans ((h k r).trans ((c.mono w) k r))⟩))
  exact .inr (.inr (.inr ⟨e,f,p,q,g,stageL _ _ _ _ _ a h,stageL _ _ _ _ _ c z⟩))

theorem separate_mono (U : Real M) (b : N M) (C : Real M) (i j t m n : N M)
    (p : m ≤ n) (x y : Real M) :
    separate U b C i j t m x y → separate U b C i j t n x y := by
  rintro (l|l|⟨w,d,h⟩|⟨e,f,r,q,g,h,z⟩)
  · exact .inl (stage_mono p _ l)
  · exact .inr (.inl (stage_mono p _ l))
  · exact .inr (.inr (.inl ⟨ll w p,d,h⟩))
  exact .inr (.inr (.inr ⟨e,tll f p,r,q,g,stage_mono p _ h,stage_mono p _ z⟩))

end MaskRead

end Directed
