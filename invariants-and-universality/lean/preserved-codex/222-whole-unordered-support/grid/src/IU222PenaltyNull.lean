import IU222TwoArrays
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


variable {W D₀ D₁ : N M → N M → Real M → N M}

def Trunc (P : Real M → Prop) (D₀ D₁ : N M → N M → Real M → N M)
    (c q m z : N M) (r : Real M) :=
  P r ∧ D₀ z m r ≤ weighted c (square z) ∧ weighted q (cubeScale z) ≤ D₁ z m r

def blocked (P : Real M → Prop) (D₀ D₁ : N M → N M → Real M → N M)
    (c q m i : N M) (r : Real M) :=
  P r ∧ ∀ z, i ≤ z → D₀ z m r ≤ weighted c (square z) ∧ weighted q (cubeScale z) ≤ D₁ z m r

theorem block_bound (ad : AD M) (p : Region M P) (h : Bank M D₀) (v : Bank M D₁)
    (f : ∀ z, 0 < z → MassLE (Trunc P D₀ D₁ c q m z) P q (S c)) :
    MassLE (fun r => ∃ i, blocked P D₀ D₁ c q m i r) P q (S c) := by
  have j : ChoiceDef M (blocked P D₀ D₁ c q m) := by
    intro Γ A i r a b
    let z := Num.norm (V.last A)
    exact (p b).and (D.allN ((a.up.le z).imp
      (((h z (Num.const _) b.up).le (weightedD (Num.const _) (weightedD z z))).and
       ((weightedD (Num.const _) (weightedD z (weightedD z z))).le (v z (Num.const _) b.up)))))
  apply mass_increasing ad p j (fun _ _ e _ g => ⟨g.1,fun _ l => g.2 _ (ll e l)⟩)
  intro i
  have u : Region M (Trunc P D₀ D₁ c q m (S i)) :=
    fun r => (p r).and (((h (Num.const _) (Num.const _) r).le (Num.const _)).and
      ((Num.const _).le (v (Num.const _) (Num.const _) r)))
  exact mass_restrict (P:=blocked P D₀ D₁ c q m i) (fun r => j (Num.const _) r) u
    (fun _ b => ⟨b.1,b.2 _ (.inr (next _))⟩) (f _ (ltS.mpr (zle _)))

theorem no_unbounded (ad : AD M) (p : Region M P) (h : Bank M D₀) (v : Bank M D₁)
    (w : ∀ z i j, i ≤ j → ∀ r, D₁ z i r ≤ D₁ z j r)
    (f : ∀ q m z, 0 < z → MassLE (Trunc P D₀ D₁ c q m z) P q (S c)) :
    Vanishes (fun r => P r ∧ Capped D₀ c r ∧ ¬CoBound D₁ r) := by
  have b : Region M (fun r => P r ∧ Capped D₀ c r ∧ ¬CoBound D₁ r) :=
    fun r => (p r).and ((cappedD h (Num.const _) r).and (coBoundD v r).neg)
  apply mass_tiny (Q:=P) b (S c)
  intro q
  let R := fun m r => P r ∧ Capped D₀ c r ∧ ∃ i, TooHigh D₁ q m i r
  have a : ChoiceDef M R := by
    intro Γ A m r u j
    exact (p j).and ((cappedD h (Num.const _) j).and (D.exN
      (tooHighD v (Num.const _) u.up (Num.norm (V.last A)) j.up)))
  have t : Region M (fun r => ∃ m, R m r) := by
    intro Γ A r y
    exact D.exN (a (Num.norm (V.last _)) y.up)
  apply mass_restrict (Q:=fun r => ∃ m, R m r) b t
  · rintro r ⟨p,e,z⟩
    obtain ⟨m,l⟩ := not_forall.mp (fun u => z ⟨q,u⟩)
    obtain ⟨i,x⟩ := not_forall.mp l
    exact ⟨m,p,e,i,fun z j => (split_lt _ _).resolve_left (fun g => x ⟨z,j,g⟩)⟩
  apply mass_increasing ad p a
  · rintro m l e r ⟨p,h,i,u⟩
    exact ⟨p,h,i,fun z j => ll (u _ j) (w z m l e r)⟩
  intro m
  have g : Region M (fun r => ∃ i, blocked P D₀ D₁ c q m i r) := by
    intro Γ A r y
    let i := Num.norm (V.last A)
    let z := Num.norm (V.last A.up)
    exact D.exN ((p y.up).and (D.allN ((i.up.le z).imp
      (((h z (Num.const _) y.up.up).le (weightedD (Num.const _) (weightedD z z))).and
        ((weightedD (Num.const _) (weightedD z (weightedD z z))).le (v z (Num.const _) y.up.up))))))
  apply mass_restrict (P:=R m) (Q:=fun r => ∃ i, blocked P D₀ D₁ c q m i r) (fun r => a (Num.const _) r) g _ (block_bound ad p h v (f q m))
  rintro r ⟨d,b,i,u⟩
  obtain ⟨l,s⟩ := b m
  exact ⟨plus i l,d,fun _ w => ⟨s _ (ll (leQ _ _) w),u _ (ll (leP _ _) w)⟩⟩

end Stopping
end IU222FO.Decode
