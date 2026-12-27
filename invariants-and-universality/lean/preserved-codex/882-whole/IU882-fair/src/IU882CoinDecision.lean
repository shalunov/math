import IU882CoinExchange
import IU882CoinMarkov
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

/-- Reading the first m bits from one tape and the remainder from the
other preserves each dyadic open budget, including at uneven depths. -/
theorem exchange_thin (m : N M) (h : Bound B k) :
    Thin (fun z => OpenAt B k (probe m z)) k := by
  let F := fun n z => ∃ i : N M, ev i ≤ n ∧ stage B k i (probe m z)
  have d : ChoiceDef M F := by
    intro Γ A i x a b
    apply D.exN
    let j := Num.norm (V.last A)
    exact ((j.add j).le a.up).and (stageD (RV.const _) (Num.const _) j (probeD m b.up))
  have l (n) : IU821FO.Local n (F n) := fun _ _ e ⟨i,f,t⟩ =>
    ⟨i,f,stageL _ _ _ _ _ (probe_near _ (e.mono f)) t⟩
  apply thin_stages d l (fun g _ ⟨i,f,t⟩ => ⟨i,ll f g,t⟩)
  · intro n
    have r : Region M (F n) := fun u => d (Num.const _) u
    apply scaled_down (leP n n) r (l n)
    apply ll _ (probe_bound m n h)
    apply stretch_mono
    exact size_mono (Q:=fun z => stage B k n (probe m z)) r (fun u => stageR _ _ _ (probeD m u)) _
      (fun _ ⟨i,f,t⟩ => stage_mono (ll (leP _ _) f) _ t)
  intro z t
  obtain ⟨n,e⟩ := (covered _ _ _).mp t
  exact ⟨ev n,n,refl _,e⟩

def Stable (P : Real M → Prop) := ∀ x y, E0 x y → P x → P y

theorem separating_null (p : Stable P) (u : ∀ x, ¬OpenAt B 0 x → P x) :
    Null (fun z => ¬OpenAt B 0 (evenPart z) ∧ ¬P (oddPart z)) := by
  intro k
  obtain ⟨m,E,t,v⟩ := truncate_open B k
  apply (exchange_thin m t).sub
  rintro z ⟨a,b⟩
  have h : OpenAt B 0 (probe m z) :=
    byContradiction fun e => b (p _ _ (exchange_right _ _ _) (u _ e))
  exact (v _ h).resolve_left fun q =>
    a (stage_open _ (stageL _ _ _ _ _ (exchange_left _ _ _) q))

/-- A positive invariant internal event has null complement. The proof
uses a closed core and the paired fair prefix exchange, on the same
raw word covers at all depths. -/
theorem decide (ad : AD M) (d : Region M P) (p : Stable P) :
    Null P ∨ Null (fun x => ¬P x) := by
  by_cases h : Null P
  · exact .inl h
  obtain ⟨W,g,u⟩ := closed_core ad d h
  have r : Region M (fun z => ¬OpenAt W 0 (evenPart z) ∧ ¬P (oddPart z)) :=
    fun t => ((openR _ _ (Baire.dEven t)).neg).and (d (Baire.dOdd t)).neg
  right
  apply byContradiction; intro e
  apply g
  apply ((forward M).sections ad r (separating_null p u)).sub
  intro x a h
  apply e
  apply h.sub
  intro y b
  change ¬OpenAt W 0 (evenPart (join x y)) ∧ ¬P (oddPart (join x y))
  rw [(Baire.parts _ _).1,(Baire.parts _ _).2]
  exact ⟨a,b⟩

end IU882.Coin
