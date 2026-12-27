import IU631Eligible
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
variable (I : Iso M Z)
variable {κ : Ordinal.{0}} {b : Tag κ → ℕ} {w : U}
variable (h : κ.toZFSet ∈ L)


/-- The very same graph readBack constructed for arbitrary position lists.
Only the use of that graph on the thinned set is new. -/
theorem mixed_necessity (ad : AD M) (ord : OrderedLaw M (I.inn h))
    (hb : IU823.Num (K Z h) b) (d : Tag κ)
    (unc : IU631.UncountableIn (K Z h))
    (hw : IU631.Witness (X Z h) 3 (IU631.graph (X Z h)) w) :
    ∃ f, IU631.Criterion Z h 3 b f := by
  obtain ⟨f,hf,decode⟩ := IU631.readBack hb d hw
  obtain ⟨B,blocks⟩ := I.blocks h hb
  obtain ⟨z,_,_,thin⟩ := native_mixed_subset ad (I.linear h) ord B (I.functional h hw)
  refine ⟨f,hf,?_⟩
  intro S hs γ
  obtain ⟨E,e,keep⟩ := I.tagImage h (allEligible hb unc hs)
  obtain ⟨P,A,H,p,_,s,bh,only⟩ := thin E e
  obtain ⟨t,inj,sub,hit⟩ := hw.2 _ (I.full h p s bh) (q (I.projectReal z),γ)
  obtain ⟨mem,one⟩ := I.restrict h blocks only t inj sub γ (I.edgeIn h hw.1.mem t z γ hit)
  obtain ⟨u,good,su,pos⟩ := IU631.retainedPad (b:=b) (S:=S) (fun i => (t i).2)
    (fun i => (keep _).mp (mem i)) one
  obtain ⟨x,hx⟩ := decode u good t inj pos _ hit
  exact ⟨x,u,good,su,hx⟩

/-- The mixed branch is the sole consumer of the category law. -/
theorem necessity (ad : AD M) (ord : OrderedLaw M (I.inn h))
    (init : IU631.InitialIn Z h) {n : ℕ} (hn : 3 ≤ n)
    (branch : IU631.Case Z h n b)
    (hw : IU631.Witness (X Z h) n (IU631.graph (X Z h)) w) :
    ∃ f, IU631.Criterion Z h n b f := by
  cases branch with
  | countable size single =>
    rw [funext single]
    exact IU631.oneBlockNecessity Z h (le_of_eq size.symm) hn hw
  | high size _ single =>
    rw [funext single]
    exact IU631.oneBlockNecessity Z h size.le hn hw
  | low size _ arity part =>
    subst n
    exact I.mixed_necessity h ad ord part.1
      ⟨0,(Ordinal.natCast_lt_omega0 0).trans size⟩ (IU631.uncountable init size) hw

end Iso
end IU631FO
