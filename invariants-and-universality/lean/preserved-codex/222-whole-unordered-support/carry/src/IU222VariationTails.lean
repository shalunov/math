import IU222VariationBank
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R : Real M → Prop} {X Y : Real M → Real M}
  {T F : N M → Real M → Prop} {a b c : N M}

theorem mass_restrict (p : Region M P) (q : Region M Q) (e : ∀ r, P r → Q r)
    (h : MassLE Q R a b) : MassLE P R a b :=
  massLE_def.mpr fun k => ll (wt_monoR a (units_mono p q e k)) (massLE_def.mp h k)

theorem mass_increasing (ad : AD M) (q : Region M Q) (d : ChoiceDef M F)
    (l : ∀ i j, i ≤ j → ∀ r, F i r → F j r) (u : ∀ i, MassLE (F i) Q a b) :
    MassLE (fun r => ∃ i, F i r) Q a b := by
  let P := fun r => ∃ i, F i r
  have p : Region M P := by
    intro Γ A r v
    exact D.exN (d (Num.norm (V.last A)) v.up)
  let B := fun i r => P r ∧ ¬F i r
  have g : ChoiceDef M B := fun i r => (p r).and (d i r).neg
  apply massLE_approx p q
  intro k
  obtain ⟨m,t⟩ := shrink_to_empty ad g (fun i j e r z => ⟨z.1,fun f => z.2 (l _ _ e r f)⟩)
    (fun r h => (h 0).1.elim fun i e => (h i).2 e) k
  exact ⟨_,_,u m,units_sub_error p (fun r => d (Num.const _) r) (fun r => g (Num.const _) r) t
    (fun r z => if h : F m r then .inl h else .inr ⟨z,h⟩), leP _ _⟩

theorem mass_scale_down (z : 0 < c) {d : N M} (l : d ≤ weighted c b)
    (h : MassLE P Q (weighted c a) d) : MassLE P Q a b := by
  apply massLE_def.mpr
  intro k
  have u := ll (massLE_def.mp h k) (wt_monoL _ l)
  rw [wt_assoc,wt_assoc] at u
  exact (total _ _).resolve_right fun g => nlt u (wt_strict z g)

def cubeScale (b : N M) := weighted b (square b)

theorem variation_normalized (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) (i o d b n k : N M) (e : plus n n ≤ b)
    (z : 0 < b) :
    MassLE (fun r => P r ∧ weighted (cubeScale b) k ≤ conditionalVariation P X Y T i o d b b n r)
      P k (S 1) := by
  apply mass_scale_down (wt_positive z (wt_positive z z)) _
    (conditional_variation_tail ad p x y t i o d b b n (weighted (cubeScale b) k))
  rw [weighted_s,wt_one,← wt_add,wt_add n,wt_comm n b,← wt_add b n]
  exact wt_monoR _ (monoR _ (wt_monoR _ e))

def PersistentExcess (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (i o d k n m : N M) (r : Real M) :=
  P r ∧ ∀ b, m ≤ b →
    weighted (cubeScale b) k ≤ conditionalVariation P X Y T i o d b b n r

theorem excessD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    (i o d : N M) {k n m : Γ → N M} {r : Γ → Real M} (a : Num A k)
    (u : Num A n) (v : Num A m) (w : RV A r) :
    D A (fun z => PersistentExcess P X Y T i o d (k z) (n z) (m z) (r z)) := by
  let b := Num.norm (V.last A)
  exact (p w).and (D.allN ((v.up.le b).imp
    ((weightedD (weightedD b (weightedD b b)) a.up).le
      (variationBankD p x y t i o d b u.up w.up))))

theorem excess_tail (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i o d k n : N M) :
    MassLE (fun r => ∃ m, PersistentExcess P X Y T i o d k n m r) P k (S 1) := by
  have q : ChoiceDef M (PersistentExcess P X Y T i o d k n) :=
    fun m r => excessD p x y t i o d (Num.const _) (Num.const _) m r
  apply mass_increasing ad p q (fun _ _ e _ g => ⟨g.1,fun _ l => g.2 _ (ll e l)⟩)
  intro m
  let b := S (plus m (plus n n))
  have v := variation_normalized ad p x y t i o d b n k
    (ll (leQ _ _) (.inr (next _))) (ltS.mpr (zle _))
  exact mass_restrict (fun r => q (Num.const _) r)
    (fun r => (p r).and ((Num.const _).le (variationD p x y t i o d b b (Num.const _) r)))
    (fun _ h => ⟨h.1,h.2 b (ll (leP _ _) (.inr (next _)))⟩) v

end IU222FO.Decode
