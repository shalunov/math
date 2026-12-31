import CohenInternal.TailMass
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

theorem Relative99.off (y : Relative99 P₁ w) (s : Thin Q₁ (S (S (lo w))))
    (g : ∀ r, P₁ r → ¬Q₁ r → Hits p (graph (join B r)) i) :
    Majority w (fun r => Hits p (graph (join B r)) i) := by
  obtain ⟨U,k,h,b⟩ := y
  obtain ⟨X,u,q⟩ := s
  let j := S (S (lo w))
  let P (n : N M) (r : Real M) := lo w ≤ n ∧
    (InCyl r w → Fault U X j n r ∨ Detect p i (Cyl r n) (graph B))
  have d : ChoiceDef M P := by
    intro Γ C J Y t x
    have f := (stageD (RV.const U) (Num.const 0) t x).or (stageD (RV.const X) (Num.const j) t x)
    exact ((Num.const _).le t).and ((inCylD x (Num.const _)).imp
      (f.or (detectD _ _ _ (cylD x t))))
  have l (n) : Local n (P n) := by
    rintro x z a ⟨v,o⟩
    refine ⟨v,fun c => ?_⟩
    rcases o (c.transfer (fun _ t => (a _ (tll t v)).symm)) with r|r
    · exact .inl (faultL _ _ _ _ _ _ a r)
    exact .inr (by rwa [← cyl_eq a])
  have z (m n) (t : m ≤ n) (x) : P m x → P n x := by
    rintro ⟨v,o⟩
    exact ⟨ll v t,fun c => (o c).imp (Or.imp (stage_mono t x) (stage_mono t x))
      (fun r => detect_later r (own x m) (by rwa [Cyl,lo_tab]))⟩
  have c (x : Real M) : ∃ n, P n x := by
    by_cases v : InCyl x w
    · by_cases a : OpenAt U 0 x
      · obtain ⟨m,t⟩ := (covered _ _ _).mp a
        exact ⟨plus (lo w) m,leP _ _,fun _ => .inl (.inl (stage_mono (leQ _ _) _ t))⟩
      by_cases f : Q₁ x
      · obtain ⟨m,t⟩ := (covered _ _ _).mp (q x f)
        exact ⟨plus (lo w) m,leP _ _,fun _ => .inl (.inr (stage_mono (leQ _ _) _ t))⟩
      obtain ⟨t,y,r,o⟩ := (cert_spec _ _ _ _).mp (g x (h x ((sample_mem w).same v) a) f)
      have e := (detect_iff p i y B).mpr ⟨t,r⟩
      exact ⟨plus (lo w) (lo y),leP _ _,fun _ => .inr (detect_later e o (leQ _ _))⟩
    exact ⟨lo w,refl _,fun a => (v a).elim⟩
  obtain ⟨n,o⟩ := bounded_stage d l z c
  have t := (o (sample w)).1
  refine ⟨n,_,blockR (P:=fun r => ¬Fault U X j n r) (fun r => (faultR _ _ _ _ r).neg)
    (sample w) (lo w),blockL (faultL _ _ _ _).neg _ t,?_,left_tail U X w k (b _ t) u t⟩
  rintro r ⟨a,b⟩
  have v := (sample_mem w).transfer a
  have h := ((o r).2 v).resolve_left b
  obtain ⟨j,s⟩ := (detect_iff _ _ _ _).mp h
  exact ⟨v,(cert_spec _ _ _ _).mpr ⟨j,_,s,own _ _⟩⟩

end CohenWords.Internal
