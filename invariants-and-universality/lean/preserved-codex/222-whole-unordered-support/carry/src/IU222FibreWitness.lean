import IU222ConditionalBayes
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P G : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}

/-- A positive posterior must have a witness over the very same
observation, even after a specified coded null set is discarded. -/
def Misses (P G : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i w a b : N M) (r : Real M) :=
  History P X w r ∧ 0 < a ∧ Prob P X Y T i w a b r ∧
    ∀ s, History P X w s → Y s = Y r → T i s → ¬G s

theorem missesD (p : Region M P) (g : Region M G) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) :
    ChoiceDef M (fun z => Misses P G X Y T (lo (lo z)) (hi (lo z)) (lo (hi z)) (hi (hi z))) := by
  intro Γ A z r u v
  let s := RV.view (V.last A)
  exact (histD p x u.lo.hi v).and (((Num.const _).lt u.hi.lo).and
    ((aboveD p x y t u.lo.lo u.lo.hi u.hi.lo u.hi.hi (y v)).and
     (allR ((histD p x u.lo.hi.up s).imp ((real_eq_d (y s) (y v.up)).imp
      ((t u.lo.lo.up s).imp (g s).neg))))))

theorem misses_null (ad : AD M) (p : Region M P) (g : Region M G) (l : AE M G)
    (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T) (i w a b : N M) :
    Vanishes (Misses P G X Y T i w a b) := by
  by_cases h : 0 < a
  · let B := Misses P G X Y T i w a b
    have q : Region M B := by
      intro Γ A r v
      have j := missesD p g x y t (Num.const (cp (cp i w) (cp a b))) v
      simpa only [B,lo_cp,hi_cp] using j
    have m : MeasuredBy (History P X w) Y B := by
      refine ⟨fun _ => And.left,fun r s v u e => ?_⟩
      simp only [B,Misses,Prob,v,u,e]
    have e := posterior_lower ad p x y t q m (i:=i) (a:=a) (b:=b) (fun _ r => r.2.2.1)
    have c : Region M (fun r => B r ∧ T i r) := fun r => (q r).and (t (Num.const _) r)
    have n : Vanishes (fun r => B r ∧ T i r) :=
      fun k => ((raw_law ad g).mp l k).sub (fun r f => f.1.2.2.2 r f.1.1 rfl f.2)
    apply byContradiction
    intro z
    obtain ⟨j,u⟩ := units_grow q z 0 b
    have v := ll (wt_monoL _ (Sle.mpr h)) (massLE_def.mp e (plus 0 j))
    rw [(units_null c).mp n,← show (1:N M) = S 0 from rfl,wt_comm 1,wt_one,wt_one] at v
    exact nlt v u
  exact vacuous_null fun _ q => h q.2.1

def RealizesTests (P G : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (r : Real M) :=
  ∀ i w a b, History P X w r → Prob P X Y T i w a b r →
    ∃ s, History P X w s ∧ Y s = Y r ∧ T i s ∧ G s

theorem realizes_ae (ad : AD M) (p : Region M P) (g : Region M G) (l : AE M G)
    (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T) :
    AE M (RealizesTests P G X Y T) := by
  let F := fun z => Misses P G X Y T (lo (lo z)) (hi (lo z)) (lo (hi z)) (hi (hi z))
  have f : ChoiceDef M F := missesD p g x y t
  have d : Region M (fun r => ∀ k, ¬F k r) := by
    intro Γ A r v
    exact D.allN (f (Num.norm (V.last _)) v.up).neg
  have b : AE M (fun r => ∀ k, ¬F k r) := by
    apply (raw_law ad d).mpr
    intro k
    apply (thin_sum ad f (k:=k) (fun _ => misses_null ad p g l x y t _ _ _ _ _)).sub
    intro r h
    obtain ⟨i,e⟩ := not_forall.mp h
    exact ⟨i,not_not.mp e⟩
  apply b.imp
  intro r h i w a b v u
  obtain ⟨c,d,m,e,q⟩ := u
  obtain ⟨_,k⟩ := between_ratios e
  have j : 0 < c := (zle _).resolve_left fun l => by rw [← l,weighted_zero] at e; exact lt0 _ e
  apply byContradiction
  intro no
  apply h (cp (cp i w) (cp (plus a c) (plus b d)))
  simp only [F,lo_cp,hi_cp]
  exact ⟨v,tll j (leQ _ _),⟨c,d,m,k,q⟩,fun s l g z n => no ⟨s,l,g,z,n⟩⟩

end IU222FO.Decode
