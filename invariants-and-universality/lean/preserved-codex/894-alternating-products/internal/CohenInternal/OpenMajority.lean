import CohenInternal.FullMass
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

theorem Relative99.majority (y : Relative99 P₁ w)
    (g : ∀ r, P₁ r → Hits p (graph (join B r)) i) :
    Majority w (fun r => Hits p (graph (join B r)) i) := by
  obtain ⟨U,k,h,b⟩ := y
  let P (n : N M) (r : Real M) := lo w ≤ n ∧
    (InCyl r w → stage U 0 n r ∨ Detect p i (Cyl r n) (graph B))
  have d : ChoiceDef M P := by
    intro Γ C J X t x
    exact ((Num.const _).le t).and ((inCylD x (Num.const _)).imp
      ((stageD (RV.const _) (Num.const _) t x).or (detectD _ _ _ (cylD x t))))
  have l (n) : Local n (P n) := by
    rintro x z a ⟨v,o⟩
    refine ⟨v,fun u => ?_⟩
    rcases o (u.transfer (fun _ t => (a _ (tll t v)).symm)) with q|q
    · exact .inl (stageL _ _ _ _ _ a q)
    exact .inr (by rwa [← cyl_eq a])
  have z (m n) (t : m ≤ n) (x) : P m x → P n x := by
    rintro ⟨v,o⟩
    exact ⟨ll v t,fun u => (o u).imp (stage_mono t x)
      (fun q => detect_later q (own x m) (by rwa [Cyl,lo_tab]))⟩
  have c (x : Real M) : ∃ n, P n x := by
    by_cases v : InCyl x w
    · by_cases a : OpenAt U 0 x
      · obtain ⟨m,t⟩ := (covered _ _ _).mp a
        exact ⟨plus (lo w) m,leP _ _,fun _ => .inl (stage_mono (leQ _ _) _ t)⟩
      obtain ⟨t,y,q,r⟩ := (cert_spec _ _ _ _).mp (g x (h x ((sample_mem w).same v) a))
      have e := (detect_iff p i y B).mpr ⟨t,q⟩
      exact ⟨plus (lo w) (lo y),leP _ _,fun _ => .inr (detect_later e r (leQ _ _))⟩
    exact ⟨lo w,refl _,fun q => (v q).elim⟩
  obtain ⟨n,o⟩ := bounded_stage d l z c
  have t := (o (sample w)).1
  refine ⟨n,_,blockR (leftR U n) (sample w) (lo w),blockL (leftL U n) _ t,
    ?_,left_larger U w k (b _ t) t⟩
  rintro r ⟨a,b⟩
  have v := (sample_mem w).transfer a
  have u := ((o r).2 v).resolve_left b
  obtain ⟨j,s⟩ := (detect_iff _ _ _ _).mp u
  exact ⟨v,(cert_spec _ _ _ _).mpr ⟨j,_,s,own _ _⟩⟩

end CohenWords.Internal
