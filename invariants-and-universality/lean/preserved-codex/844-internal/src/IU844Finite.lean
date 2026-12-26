import IU844Ideal
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w c a b n f : M}
set_option maxHeartbeats 4800000

theorem ZF.comparable (zf : ZF M) (hw : Omega w) (ha : a ∈ᵐ w) (hb : b ∈ᵐ w) :
    Sub a b ∨ Sub b a := by
  rcases zf.trichotomy hw ha hb with r|r|r
  · exact .inl (zf.transitiveNat hw hb a r)
  · subst b
    exact .inl (.refl _)
  · exact .inr (zf.transitiveNat hw ha b r)

/-- Finite bounding in the structure, including nonstandard finite domains. -/
theorem ZF.finiteBound (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w)
    (R : M → M → Prop) (dR : Internal₂ R)
    (hR : ∀ i, i ∈ᵐ n → ∃ k, k ∈ᵐ w ∧ R i k) :
    ∃ j, j ∈ᵐ w ∧ ∀ i, i ∈ᵐ n → ∃ k, k ∈ᵐ j ∧ R i k := by
  let Good := fun m => Sub m n → ∃ j, j ∈ᵐ w ∧ ∀ i, i ∈ᵐ m → ∃ k, k ∈ᵐ j ∧ R i k
  have d : PredD (fun v : Fin 1 → M => Good (v 0)) := by
    unfold Good Sub
    repeat' first | apply dR | in_step
  suffices g : ∀ m, m ∈ᵐ w → Good m from g n hn (.refl _)
  refine zf.inductionOn hw Good d ?_ ?_
  · intro m e _
    exact ⟨n,hn,fun i hi => absurd hi (e i)⟩
  · intro m p _ s ih hp
    obtain ⟨j,hj,hprev⟩ := ih (s.sub.trans hp)
    obtain ⟨k,hk,hp'⟩ := hR m (hp m s.mem)
    obtain ⟨l,sl,hl⟩ := hw.1.2 k hk
    have big : ∃ z, z ∈ᵐ w ∧ Sub j z ∧ k ∈ᵐ z := by
      rcases zf.comparable hw hj hl with x|x
      · exact ⟨l,hl,x,sl.mem⟩
      · exact ⟨j,hj,.refl _,x k sl.mem⟩
    obtain ⟨z,hz,hjz,hkz⟩ := big
    refine ⟨z,hz,?_⟩
    intro i hi
    rcases (s i).1 hi with r|r
    · obtain ⟨u,hu,hru⟩ := hprev i r
      exact ⟨u,hjz u hu,hru⟩
    · subst i
      exact ⟨k,hkz,hp'⟩

def InjectiveGraph (f : M) : Prop :=
  ∀ i j k, App f i k → App f j k → i = j

/-- Distinct codes of successive prefixes eventually escape each internally finite set. -/
theorem InjectiveGraph.escape (inj : InjectiveGraph f) (zf : ZF M) (hw : Omega w)
    (hf : Maps f w w) (hn : n ∈ᵐ w) :
    ∃ j, j ∈ᵐ w ∧ ∀ i k, i ∈ᵐ w → Sub j i → App f i k → Sub n k := by
  let R := fun k i => App f i k ∨ ¬ ∃ j, App f j k
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R
    inside
  have hR : ∀ k, k ∈ᵐ n → ∃ i, i ∈ᵐ w ∧ R k i := by
    intro k _
    by_cases h : ∃ j, App f j k
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,hf.1.domain hj,.inl hj⟩
    · exact ⟨n,hn,.inr h⟩
  obtain ⟨j,hj,cover⟩ := zf.finiteBound hw hn R dR hR
  refine ⟨j,hj,?_⟩
  intro i k hi hji hk
  have hkw := hf.2 i k hi hk
  rcases zf.trichotomy hw hn hkw with r|r|r
  · exact zf.transitiveNat hw hkw n r
  · subst k
    exact .refl _
  · obtain ⟨u,hu,hr⟩ := cover k r
    rcases hr with he|he
    · obtain rfl := inj i u k hk he
      exact absurd (hji i hu) (zf.not_mem_self _)
    · exact absurd ⟨i,hk⟩ he

theorem Graph.sameDomain {g x y : M} (h : Graph g x) (k : Graph g y) : Sub x y := by
  intro i hi
  obtain ⟨v,hv⟩ := h.total hi
  exact k.domain hv

def PrefixCodes (w code play indices : M) : Prop :=
  Maps indices w w ∧ ∀ n k, App indices n k →
    ∃ s, Maps s n w ∧ PrefixEq s play n ∧ App code s k

theorem PrefixCodes.distinct {code play : M} (h : PrefixCodes w code play f)
    (zf : ZF M) (inj : InjectiveGraph code) : InjectiveGraph f := by
  intro i j k hi hj
  obtain ⟨s,hs,_,hsk⟩ := h.2 i k hi
  obtain ⟨t,ht,_,htk⟩ := h.2 j k hj
  obtain rfl := inj s t k hsk htk
  exact zf.extSub (hs.1.sameDomain ht.1) (ht.1.sameDomain hs.1)

namespace FO
variable {α : Type} {x y z : (α → M) → M}
theorem uniqueApp (hx : TermD x) (hy : TermD y) :
    PredD (fun v => ∃! t, App (x v) (y v) t) := by
  unfold ExistsUnique
  inside

theorem graph (hx : TermD x) (hy : TermD y) :
    PredD (fun v => Graph (x v) (y v)) := by
  unfold Graph
  repeat' first | apply FO.uniqueApp | in_step

theorem maps (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => Maps (x v) (y v) (z v)) := by
  unfold Maps
  repeat' first | apply FO.graph | in_step

theorem pref (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => PrefixEq (x v) (y v) (z v)) := by
  unfold PrefixEq
  inside

end FO

theorem ZF.prefixCodes (zf : ZF M) (hw : Omega w) {play code H : M}
    (hplay : Maps play w w) (hist : Histories w H) (hc : Maps code H w) :
    ∃ f, PrefixCodes w code play f := by
  let R := fun i k => ∃ s, Maps s i w ∧ PrefixEq s play i ∧ App code s k
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R
    repeat' first | apply FO.maps | apply FO.pref | in_step
  have tR : ∀ n, n ∈ᵐ w → ∃! k, R n k := by
    intro i hi
    obtain ⟨s,hs,hp⟩ := zf.restrict hplay.1 (zf.natSub hw hi)
    have ms : Maps s i w := ⟨hs,fun j k hj hsj =>
      hplay.2 j k (zf.natSub hw hi j hj) ((hp j hj k).1 hsj)⟩
    obtain ⟨k,hk⟩ := hc.1.total ((hist s).2 ⟨i,hi,ms⟩)
    refine ⟨k,⟨s,ms,hp,hk⟩,?_⟩
    rintro l ⟨t,ht,hpt,hct⟩
    obtain rfl := zf.graph_ext hs ht.1 fun j hj v => (hp j hj v).trans (hpt j hj v).symm
    exact hc.1.unique hct hk
  obtain ⟨f,hf,hr⟩ := zf.graphOf R w dR tR
  refine ⟨f,⟨hf,?_⟩,fun n k hk => ((hr n k).1 hk).2⟩
  intro i k _ hk
  obtain ⟨_,s,_,_,hsk⟩ := (hr i k).1 hk
  exact hc.2 s k (hc.1.domain hsk) hsk

end IU844
