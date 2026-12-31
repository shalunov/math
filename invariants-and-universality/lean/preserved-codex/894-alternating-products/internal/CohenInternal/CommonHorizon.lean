import CohenInternal.Tickets
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

theorem missedD (p : Op M) (B R : Real M) (f : Inside a) :
    LocalPred M (fun j => ¬Hits p (graph (join B R)) (a j)) :=
  fun i => (hitsD p (RV.const _) ((FnV.fixed f).call i)).neg

theorem unresolvedD (p : Op M) (B R : Real M) (f : Inside a) (n : N M) :
    LocalPred M (fun j => ¬Detected p B R (a j) n) :=
  fun i => (detectedD p (RV.const _) (RV.const _) ((FnV.fixed f).call i) (Num.const _)).neg

/-- Common finite observation depth over all children inside the cylinder
outside the two exceptional open sets. -/
theorem common_depth (f : Inside a) (p : Op M) (B U X : Real M) (m b w j : N M)
    (g : ∀ r, InCyl r w → ¬OpenAt U 0 r → ¬OpenAt X j r →
      Rare m b (fun i => ¬Hits p (graph (join B r)) (a i))) :
    ∃ n, lo w ≤ n ∧ ∀ r, InCyl r w → ¬Fault U X j n r →
      Rare m b (fun i => ¬Detected p B r (a i) n) := by
  let P (n : N M) (r : Real M) := lo w ≤ n ∧
    (InCyl r w → Fault U X j n r ∨ Rare m b (fun i => ¬Detected p B r (a i) n))
  have d : ChoiceDef M P := by
    intro Γ C J Y t x
    have e := (stageD (RV.const U) (Num.const 0) t x).or (stageD (RV.const X) (Num.const j) t x)
    apply D.and ((Num.const _).le t)
    apply D.imp (inCylD x (Num.const _))
    apply D.or e
    apply rareD (Q:=fun z i => ¬Detected p B (Y z) (a i) (J z)) (Num.const m) (Num.const b)
    exact (detectedD p (RV.const _) x.up ((FnV.fixed f).call (Num.norm (V.last C))) t.up).neg
  have l (n) : Local n (P n) := by
    rintro x z e ⟨v,o⟩
    refine ⟨v,fun c => ?_⟩
    rcases o (c.transfer (fun _ t => (e _ (tll t v)).symm)) with r|r
    · exact .inl (faultL _ _ _ _ _ _ e r)
    exact .inr (by unfold Detected at r ⊢;rwa [← cyl_eq e])
  have z (m₀ n) (t : m₀ ≤ n) (x) : P m₀ x → P n x := by
    rintro ⟨v,o⟩
    exact ⟨ll v t,fun c => (o c).imp (Or.imp (stage_mono t x) (stage_mono t x))
      (fun r => r.sub (unresolvedD _ _ _ f _) (unresolvedD _ _ _ f _)
        (fun _ _ q y => q (y.persists t)))⟩
  have c (x : Real M) : ∃ n, P n x := by
    by_cases v : InCyl x w
    · by_cases q : OpenAt U 0 x
      · obtain ⟨m,t⟩ := (covered _ _ _).mp q
        exact ⟨plus (lo w) m,leP _ _,fun _ => .inl (.inl (stage_mono (leQ _ _) _ t))⟩
      by_cases y : OpenAt X j x
      · obtain ⟨m,t⟩ := (covered _ _ _).mp y
        exact ⟨plus (lo w) m,leP _ _,fun _ => .inl (.inr (stage_mono (leQ _ _) _ t))⟩
      obtain ⟨k,r⟩ := finite_seen p B x f m
      exact ⟨plus (lo w) k,leP _ _,fun _ => .inr
        ((g _ v q y).sub (missedD _ _ _ f) (unresolvedD _ _ _ f _)
          (fun i a o h => o ((r i a h).persists (leQ _ _))))⟩
    exact ⟨lo w,refl _,fun a => (v a).elim⟩
  obtain ⟨n,o⟩ := bounded_stage d l z c
  exact ⟨n,(o (sample w)).1,fun r u a => ((o r).2 u).resolve_left a⟩

end CohenWords.Internal
