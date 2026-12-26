import IU822Bans

/-! The prescribed-law game of §8.2.2. The payoff is separated on the
internal space of all natural plays. Against II, charge the entire strategy
tree to the single budget sequence indexed by finite paired words. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb StrategyCoding Oracle
universe u
variable {M : Type u} [L.Structure M]

def clearBans (μ β z r : M) : Prop :=
  ∀ p i u q B, prefixOf z p i → evenPart p i u → app z i q →
    charged μ β u q B → ¬ mem r B

def solovay (A μ β P z : M) : Prop :=
  ∃ r w, writesPair z r w ∧ mem r P ∧ winningCode A r w ∧ clearBans μ β z r

namespace Code

theorem dclearBans {α : Type} (μ β z r : α) :
    Expressible (M := M) (fun valuation => clearBans (valuation μ) (valuation β) (valuation z) (valuation r)) :=
  dall (dall (dall (dall (dall (dimp (dprefixOf (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dimp (devenPart (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dimp (dapp (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dimp (dcharged (.inl (.inl (.inl (.inl (.inl μ))))) (.inl (.inl (.inl (.inl (.inl β))))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dnot (dmem (.inl (.inl (.inl (.inl (.inl r))))) (.inr ())))))))))))

theorem dsolovay {α : Type} (A μ β P z : α) :
    Expressible (M := M) (fun valuation => solovay (valuation A) (valuation μ) (valuation β) (valuation P) (valuation z)) :=
  dex (dex (dand (dwritesPair (.inl (.inl z)) (.inl (.inr ())) (.inr ())) (dand (dmem (.inl (.inr ())) (.inl (.inl P))) (dand (dwinningCode (.inl (.inl A)) (.inl (.inr ())) (.inr ())) (dclearBans (.inl (.inl μ)) (.inl (.inl β)) (.inl (.inl z)) (.inl (.inr ())))))))

end Code

theorem writesPair.unique (h : M ⊨ zf) {z r w x y : M} (hz : baire z)
    (hp : writesPair z r w) (hq : writesPair z x y) : r = x ∧ w = y := by
  have same (i : M) (hi : nat i) :
      (∀ a, app r i a ↔ app x i a) ∧ (∀ b, app w i b ↔ app y i b) := by
    obtain ⟨e,t,a,b,he,ht,hab,ha,hb⟩ := hp.2.2 i hi
    obtain ⟨f,u,c,d,hf,hu,hcd,hc,hd⟩ := hq.2.2 i hi
    have ef := zf_add_unique h he hf
    subst f
    obtain ⟨_,_,gz⟩ := hz
    have eu := app_unique gz ht hu
    subst u
    obtain ⟨rfl,rfl⟩ := hab.inj h hcd
    exact ⟨CodeChoice.eq_move (hp.1.baire h) (hq.1.baire h) ha hc,
      CodeChoice.eq_move (hp.2.1.baire h) (hq.2.1.baire h) hb hd⟩
  exact ⟨SplitProof.binary_ext h hp.1 hq.1 (fun i hi => (same i hi).1),
    SplitProof.binary_ext h hp.2.1 hq.2.1 (fun i hi => (same i hi).2)⟩

namespace Solovay

def pairMove (r w n q : M) : Prop :=
  ∃ a b, (app r n a) ∧ ((app w n b) ∧ (pairCode a b q))

theorem dpairMove {α : Type} (r w n q : α) :
    Expressible (M := M) (fun valuation => pairMove (valuation r) (valuation w) (valuation n) (valuation q)) :=
  dex (dex (dand (dapp (.inl (.inl r)) (.inl (.inl n)) (.inl (.inr ()))) (dand (dapp (.inl (.inl w)) (.inl (.inl n)) (.inr ())) (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl q))))))

def movePair (r w n p : M) : Prop :=
  ∃ q, (orderedPair p n q) ∧ (pairMove r w n q)

theorem dmovePair {α : Type} (r w n p : α) :
    Expressible (M := M) (fun valuation => movePair (valuation r) (valuation w) (valuation n) (valuation p)) :=
  dex (dand (dorderedPair (.inl p) (.inl n) (.inr ())) (dpairMove (.inl r) (.inl w) (.inl n) (.inr ())))

theorem pairTape (h : M ⊨ zf) {r w : M} (hr : binary r) (hw : binary w) :
    ∃ x, baire x ∧ ∀ n q, nat n → (app x n q ↔ pairMove r w n q) := by
  obtain ⟨W,hW,gr⟩ := hr.baire h
  obtain ⟨U,hU,gw⟩ := hw.baire h
  have hd : (Set.univ : Set M).Definable₂ L {p | movePair r w p.1 p.2} :=
    parameters (M := M) (n := 2) (k := 2)
      (dmovePair (α := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0) (.inr 1)) ![r,w]
  have ht : ∀ n, mem n W → ∃! q, pairMove r w n q := by
    intro n hn
    obtain ⟨a,ha,_⟩ := gr.2 n hn
    obtain ⟨b,hb,_⟩ := gw.2 n ((hU.mem_iff _).mpr ((hW.mem_iff _).mp hn))
    obtain ⟨q,hq⟩ := pairCode_total h ((hW.mem_iff _).mp (app_typed gr ha).2)
      ((hU.mem_iff _).mp (app_typed gw hb).2)
    refine ⟨q,⟨a,b,ha,hb,hq⟩,?_⟩
    rintro t ⟨c,d,hc,hd',ht⟩
    have ec := app_unique gr ha hc
    have ed := app_unique gw hb hd'
    subst c d
    exact ht.unique h hq
  obtain ⟨x,gx,ex⟩ := CodeChoice.replaceGraph h W W (pairMove r w) hd ht (by
    rintro _ _ _ ⟨_,_,_,_,hq⟩
    exact (hW.mem_iff _).mpr hq.2.2.1)
  exact ⟨x,⟨W,hW,gx⟩,fun n q hn => ex n q ((hW.mem_iff _).mpr hn)⟩

theorem play (h : M ⊨ zf) {r w s : M} (hs : strategy s) (hr : binary r)
    (hw : binary w) : ∃ z, baire z ∧ followsII z s ∧ writesPair z r w := by
  obtain ⟨x,hx,ex⟩ := pairTape h hr hw
  obtain ⟨z,hz,hf,hd⟩ := zf_playAgainstII h hs hx
  refine ⟨z,hz,hf,hr,hw,?_⟩
  intro n hn
  obtain ⟨e,he,heq⟩ := hd n hn
  obtain ⟨_,hW,gx⟩ := hx
  obtain ⟨q,hq,_⟩ := gx.2 n ((hW.mem_iff _).mpr hn)
  obtain ⟨a,b,ha,hb,hab⟩ := (ex n q hn).mp hq
  exact ⟨e,q,a,b,he,(heq q).mpr hq,hab,ha,hb⟩

theorem at_odd (h : M ⊨ zf) {s z p i q u : M} (hz : baire z) (hf : followsII z s)
    (hp : prefixOf z p i) (hu : evenPart p i u) (hq : app z i q) : app s p q := by
  obtain ⟨j,e,_,he,hi,_⟩ := hu.2
  obtain ⟨d,l,t,a,hd,hl,ht,ha,hza⟩ := hf j he.nat.1
  have ed := zf_add_unique h he hd
  subst d
  have el := zf_succ_unique h hi hl
  subst l
  have et := CodeChoice.prefix_eq h (agrees_refl z i) hp ht
  subst t
  obtain ⟨_,_,gz⟩ := hz
  exact app_unique gz hza hq ▸ ha

theorem avoids (h : M ⊨ zf) {s μ β z r w F : M}
    (hall : ∀ k B, banAt s μ β k B → app F k B) (ho : ¬ inUnion F r)
    (hz : baire z) (hf : followsII z s) (hw : writesPair z r w) :
    clearBans μ β z r := by
  intro p i u q B hp hu hq hc hB
  have hsq := at_odd h hz hf hp hu hq
  obtain ⟨k,_,_,hk,_⟩ := id hc
  have hb := hc.against h hz hw hf hp hsq hu hk
  exact ho ⟨k,B,hk.nat,hall k B hb,hB⟩

/-- Separation gives the internal all-payoff AD instance at the charged game. -/
theorem determine (h : M ⊨ zf) (had : internalAD M) (A μ β P : M) :
    ∃ s, strategy s ∧
      ((∀ z, baire z → followsI z s → solovay A μ β P z) ∨
       (∀ z, baire z → followsII z s → ¬ solovay A μ β P z)) := by
  have hd : (Set.univ : Set M).Definable₁ L {z | solovay A μ β P z} :=
    parameters (M := M) (n := 4) (k := 1)
      (dsolovay (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0))
      ![A,μ,β,P]
  obtain ⟨B,hB⟩ := zf_baireCarrier h
  obtain ⟨T,hT⟩ := zf_separation h B hd
  obtain ⟨s,hs,hw⟩ := had T (fun z hz => (hB z).mp ((hT z).mp hz).1)
  refine ⟨s,hs,?_⟩
  rcases hw with hi | hii
  · exact .inl fun z hz hf => ((hT z).mp (hi z hz hf)).2
  · exact .inr fun z hz hf hv => hii z hz hf ((hT z).mpr ⟨(hB z).mpr hz,hv⟩)

end Solovay

/-- The budget hypothesis rules out every winning strategy for II. Choose r
outside all its charges, then a winning record w for the section at r, and
use the internal paired tape to write both against the alleged strategy. -/
theorem ad_solovay (h : M ⊨ zf) (had : internalAD M) (A : M) {μ β Y P : M}
    (hm : borelProbability μ) (hβ : sequenceIn β Y)
    (hcost : ∀ F D, sequenceIn F D →
      (∀ k B a, nat k → app F k B → app β k a → ∃ v, app μ B v ∧ sub v a) →
      ∃ r, mem r P ∧ ¬ inUnion F r)
    (hP : cantorSubset P) :
    ∃ s, strategy s ∧ ∀ z, baire z → followsI z s → solovay A μ β P z := by
  obtain ⟨s,hs,hi | hii⟩ := Solovay.determine h had A μ β P
  · exact ⟨s,hs,hi⟩
  obtain ⟨F,D,_,hF,eF,hall⟩ := zf_bans h hs hm β
  obtain ⟨r,hr,ho⟩ := hcost F D hF (by
    intro k B a hk hB ha
    exact ((eF k B hk).mp hB).budget h hm hβ ha)
  obtain ⟨w,hw⟩ := ad_winningCode h had A (hP r hr)
  obtain ⟨z,hz,hf,hwrite⟩ := Solovay.play h hs (hP r hr) hw.binary_code
  exact (hii z hz hf ⟨r,w,hwrite,hr,hw,Solovay.avoids h hall ho hz hf hwrite⟩).elim

end IU822Internal
