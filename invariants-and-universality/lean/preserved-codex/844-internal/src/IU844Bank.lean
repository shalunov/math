import IU844CompactCode

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c Y q τ D T S code H K z coin : M}
set_option maxHeartbeats 15400000

theorem ZF.emptyCompact (zf : ZF M) (hw : Omega w) (hz : EmptySet z) :
    Compact w c z := by
  refine ⟨fun x hx => absurd hx (hz x),?_⟩
  intro U _ _
  exact ⟨z,z,fun x hx => absurd hx (hz x),zf.zmem hw hz,emptyEquip hz hz,
    fun x hx => absurd hx (hz x)⟩

theorem FullLaw.emptySmall (h : FullLaw w Y τ) (hz : EmptySet z) :
    Small q τ z := by
  refine ⟨z,fun y => ⟨fun hy => absurd hy (hz y),?_⟩,h.empty_null hz⟩
  rintro ⟨x,hx,_⟩
  exact absurd hx (hz x)

def Epsilon (w n ε : M) : Prop :=
  ∃ j k, Succ n j ∧ Succ j k ∧ Dyadic w k ε

/-- A dyadic reserve of any positive size suffices for the compact step.
The legal offer at n continues to have the exact printed strict cutoff. -/
def Prices (w c D T S : M) : Prop :=
  ∀ n i s, App D n i → Maps s i w →
    ∃ ε ρ, (∃ m, m ∈ᵐ w ∧ Epsilon w m ε) ∧ Positive w ε ∧ Price w c D T S n s ε ρ

def Fits (w c q τ D T S code a K : M) : Prop :=
  Small q τ K ∧ ∀ n i s, App D n i → Maps s i w → App code s a →
    Protects w c D T S n s K

namespace FO
theorem possible (w D T S : M) : Internal₃ (Possible w D T S) := by
  intro α n s V hn hs hv
  unfold Possible
  repeat' first | apply FO.elicit | in_step

theorem protects (w c D T S : M) : Internal₃ (Protects w c D T S) := by
  intro α n s K hn hs hk
  unfold Protects
  repeat' first | apply FO.possible | apply FO.hull | in_step

theorem fits (w c q τ D T S code : M) : Internal₂ (Fits w c q τ D T S code) := by
  intro α a K ha hk
  unfold Fits
  repeat' first | apply FO.small | apply FO.protects | apply FO.maps | in_step
end FO

theorem Prices.bank (prices : Prices w c D T S) (zf : ZF M) (hw : Omega w) (ad : AD w)
    (hc : Cantor w c) (ht : FullProbability w Y τ)
    (hd : DoubleRun w D) (hh : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code)
    (avoid : CompactAvoidance w c Y q) (pureLaw : ¬ HasPart w c Y q τ) :
    ∃ B, Bank w c q τ B ∧ Protected w c D T S code B := by
  have single : ∀ a, a ∈ᵐ w → ∃ K, Compact w c K ∧ Fits w c q τ D T S code a K := by
    intro a _
    by_cases hit : ∃ n i s, App D n i ∧ Maps s i w ∧ App code s a
    · obtain ⟨n,i,s,hi,ms,ca⟩ := hit
      obtain ⟨ε,ρ,_,pos,pr⟩ := prices n i s hi ms
      obtain ⟨K,ck,sk,pk⟩ := pr.protect zf hw avoid ht pureLaw pos
      refine ⟨K,ck,sk,?_⟩
      intro n' i' s' hi' ms' ca'
      obtain rfl := inj s s' a ca ca'
      obtain rfl := zf.extSub (ms.1.sameDomain ms'.1) (ms'.1.sameDomain ms.1)
      obtain rfl := hd.injective zf hw n n' i hi hi'
      exact pk
    · obtain ⟨z,hz⟩ := zf.empty
      exact ⟨z,zf.emptyCompact hw hz,ht.1.emptySmall hz,
        fun n i s app m c' => False.elim (hit ⟨n,i,s,app,m,c'⟩)⟩
  obtain ⟨B,hB,fit⟩ :=
    ad.chooseCompact zf hw hc hh mc inj (FO.fits w c q τ D T S code) single
  refine ⟨B,⟨hB,fun i K _ app => ⟨(fit i K app).1,(fit i K app).2.1⟩⟩,?_⟩
  exact fun n i s a K h ms ca ak => (fit a K ak).2.2 n i s h ms ca

/-- Simultaneous selection and the continuous read on the same domain. -/
theorem Prices.separationRead (prices : Prices w c D T S)
    (zf : ZF M) (hw : Omega w) (ad : AD w)
    (hc : Cantor w c) (hq : CountableQuotient w c Y q) (ht : FullProbability w Y τ)
    (hd : DoubleRun w D) (hh : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code)
    (avoid : CompactAvoidance w c Y q) (pureLaw : ¬ HasPart w c Y q τ) :
    ∃ B A g, Bank w c q τ B ∧ Protected w c D T S code B ∧
      Outside w c B A ∧ ReadsAll w B A g ∧ ContinuousRead w A g := by
  obtain ⟨B,hb,pr⟩ := prices.bank zf hw ad hc ht hd hh mc inj avoid pureLaw
  obtain ⟨A,_,ha,_,_⟩ := hb.outside zf hw hq.1.1 ht.1
  obtain ⟨g,hg⟩ := hb.existsRead zf hw hc ha
  exact ⟨B,A,g,hb,pr,ha,hg,hg.continuous zf hw hb.1⟩

end IU844
