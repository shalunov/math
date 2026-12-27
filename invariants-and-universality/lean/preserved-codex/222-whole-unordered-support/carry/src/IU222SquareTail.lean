import IU222EnergyBound
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}
    {J : Real M → N M} {m : N M}

theorem layer_markov (ad : AD M) (p : Region M P) (u : IndexD M J)
    (l : ∀ r, J r ≤ m) (c : N M) :
    Under (timesCost c (units (fun r => P r ∧ c ≤ J r))) (layers J m P) := by
  have t : Region M (fun r => c ≤ J r) := fun r => (Num.const _).le (u r)
  apply charge_partition (multiply_ad (test_ad ad t) c) (layers_ad ad u m) p u (fun r _ => l r)
  intro i v
  let Q := fun r => P r ∧ J r = i
  have q : Region M Q := fun r => (p r).and ((u r).eq (Num.const _))
  have h : Region M (fun r => Q r ∧ c ≤ J r) := fun r => (q r).and (t r)
  apply exact_under
  intro k
  rw [layers_constant u q v (fun _ e => e.2),multiply,timesCost,testCost]
  rcases total c i with f|f
  · exact ll (wt_monoR _ (units_mono h q (fun _ => And.left) k)) (wt_monoL _ f)
  have z := (units_null (P:=fun r => Q r ∧ c ≤ J r) h).mp (vacuous_null
    (fun r e => nlt (by have z := e.2; rwa [e.1.2] at z) f))
  rw [z,weighted_zero]; exact zle _

def digitRanks (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i b o d j : N M) := rankAt P X Y T i b (baseAt o d j)

theorem digitRanksD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b o d : N M) : Indices M (digitRanks P X Y T i b o d) :=
  fun j r => rankD p x y t i b (baseD (Num.const o) (Num.const d) j) r

theorem digit_energy (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b o d n : N M) :
    EnergyBound P (digitRanks P X Y T i b o d) b n :=
  energy_bound ad p (digitRanksD p x y t i b o d)
    (fun _ r => (rank_spec p x y t i b _ r).2)
    (fun n => energy_step ad p x y t i b (base_mono _ _ (.inr (next n)))) n

/-- At every internal precision b and length n, on the original law.
The right hand coefficient is b² + 2nb. -/
theorem digit_energy_tail (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) (i b o d n c : N M) :
    MassLE (fun r => P r ∧ c ≤ pathEnergy (digitRanks P X Y T i b o d) n r)
      P c (plus (square b) (weighted n (plus b b))) := by
  let J := digitRanks P X Y T i b o d
  have g : Indices M J := digitRanksD p x y t i b o d
  have l : ∀ i r, J i r ≤ b := fun _ r => (rank_spec p x y t i b _ r).2
  have v : IndexD M (pathEnergy J n) := fun r => pathD g (Num.const _) r
  obtain ⟨e,z⟩ := (layer_markov ad p v (path_bound g l n) c).trans
    (energy_ceiling ad p g l (digit_energy ad p x y t i b o d n))
  exact massLE_of_error (fun r => (p r).and ((Num.const _).le (v r))) p e z

end IU222FO.Decode
