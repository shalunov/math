import IU841RowNull
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


theorem trackEq (h : d.ZF) {u v : NatI h → Money h} (tu : tracked h u) (tv : tracked h v)
    (n : NatI h) (zero : u 0 = v 0) (step : ∀ i, i < n → u i = v i → u i.next = v i.next) :
    u n = v n := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa,ea⟩ := tu
  obtain ⟨b,fb,eb⟩ := tv
  let R (i : M) := IU842.sub i n.val → ∀ x y, IU842.G a i x → IU842.G b i y → x = y
  have eq (i : NatI h) : (i ≤ n → u i = v i) ↔ R i.val := by
    constructor
    · intro e le x y ax by'
      rw [fa.unique ax (ea i) i.nat,fb.unique by' (eb i) i.nat,e le]
    · exact fun t le => Mass.ext (t le _ _ (ea i) (eb i))
  refine internalInd h (fun i => i ≤ n → u i = v i) R (by fm) eq (fun _ => zero) ?_ n le_rfl
  intro i ih le
  have lt := lt_of_lt_of_le (NN.nextGt i) le
  exact step i lt (ih lt.le)

theorem wholeNumbers (h : d.Inputs K) : tracked h.zf (grid h 0) := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨f,ff,ef⟩ := (zf842 h.zf).assign d.w (gridCode d d.z) (by fm) (IU842.cut d.z d.w)
    (fun i ni => ⟨_,(gridCodeIff h 0 ⟨i,ni⟩ _).mpr rfl,
      fun _ e => (gridCodeIff h 0 ⟨i,ni⟩ _).mp e⟩)
    (fun _ _ _ ⟨_,_,c,_⟩ => c)
  exact ⟨f,ff,fun i => (ef _ _).mpr ⟨i.nat,(gridCodeIff h 0 i _).mpr rfl⟩⟩

theorem pulse (h : d.Inputs K) {u v : NatI h.zf → Money h.zf} (q : Sums h.zf u v) (j : NatI h.zf)
    (before : ∀ i, i < j → u i = 1) (after : ∀ i, j ≤ i → u i = 0)
    (k : NatI h.zf) (jk : j ≤ k) : v k = grid h 0 j := by
  have t : v j = grid h 0 j := trackEq h.zf q.tr (wholeNumbers h) j
    (by rw [q.zero,gridZero]) (by
      intro i ij e
      have one : grid h 0 1 = 1 := by simpa only [denomZero] using gridUnit h 0
      rw [q.next,e,before _ ij,← NN.addOne,gridAdd,one])
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa,ea⟩ := q.tr
  refine internalTail h.zf (fun i => v i = grid h 0 j)
    (fun i => IU842.G a i (grid h 0 j).val) (by fm) ?_ j t ?_ k jk
  · intro i
    exact ⟨fun e => e ▸ ea i,fun p => Mass.ext (fa.unique (ea i) p i.nat)⟩
  · intro i ji e
    rw [q.next,e,after i ji,add_zero]

theorem pulseLayers (hl : d.fair L) (p : Layers h d.C L f n u)
    (q : Sums h.zf u v) (ff : fn (el d.C) d.num f)
    (nx : d.num x) (xi : le x d.I) (ae : d.AE L (fun i => ap f i x)) :
    approx h n v = low h nx.1 n := by
  obtain ⟨Z,_,lz,ae⟩ := ae
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have z := zf842 h.zf
  have lm := (c.law h (z.fullField d.C)).mp hl.1.1
  let j := dig h.zf nx.1 n
  have le : j ≤ Dn h n := xi _ _ _ (digitAt h.zf nx.1 n) (digitAt h.zf h.unitCode.1.1 n)
  have before (i : NatI h.zf) (ij : i < j) : u i = 1 := by
    obtain ⟨_,⟨a,ea,av⟩,_⟩ := p.value i
    obtain ⟨b,bv,eb⟩ := adjoinNull h hl.1.1 av lz
    have e := h.zf.ext b d.C (fun t => by
      refine ⟨(apTyped hl.1.1.1.1 bv).1 t,fun tc => ?_⟩
      by_cases tz : E t Z
      · exact (eb _).mpr (.inr tz)
      exact (eb _).mpr (.inl ((ea _).mpr ⟨tc,x,j.val,ae _ tc tz,digitAt h.zf nx.1 n,ij⟩)))
    subst b
    have eq := apUnique hl.1.1.1 bv hl.1.2
    rw [eq] at av
    exact (p.mass c lm i ea).symm.trans
      (Mass.ext (z.valMass lm (c.forward h av (matchOne h Mass.isOne))))
  have after (i : NatI h.zf) (ji : j ≤ i) : u i = 0 := by
    obtain ⟨_,⟨a,ea,_⟩,_⟩ := p.value i
    have az := subNull h hl.1.1 lz (show sub a Z from by
      intro t ta
      by_contra nt
      obtain ⟨tc,y,k,ty,yk,ik⟩ := (ea t).mp ta
      rw [apUnique ff ty (ae t tc nt)] at yk
      rw [apUnique nx.1 yk (digitAt h.zf nx.1 n)] at ik
      exact ji.not_gt ik)
    exact (p.mass c lm i ea).symm.trans (Mass.ext (z.valMass lm (c.forward h az (matchZero h))))
  unfold approx
  exact (congrArg (fun a : Money h.zf => a.divN (denomPos h n)) (pulse h q j before after (Dn h n) le)).trans
    ((dividedGrid h n 0 j).trans (congrArg (fun l => grid h l j) (add_zero n)))

theorem constProb (h : d.Inputs K) (hl : d.fair L) (A : M) (pa : d.prob d.Y A)
    (B : M) (eb : d.event B) (x : M) (nx : d.num x)
    (ae : d.AE L (fun i => read A (ap B i) x)) : d.row L A B x := by
  obtain ⟨_,_,a,_,ax⟩ := h.witness hl ae
  have xi := (regularity h).mono A pa.1 _ _ _ _ ax pa.2 (apTyped pa.1.1.1 ax).1
  obtain ⟨r,f,ff,ef,val⟩ := rows h hl A pa.1 B eb
  have ae' := ae.mono (Q := fun i => ap f i x) (fun i ic e => (ef _ _ ic).mpr e)
  obtain ⟨a',fa⟩ := realize h nx
  obtain ⟨b,fb⟩ := realize h val.1
  have mb : matchCut d r b.val := (matchIff h).mpr ⟨val.1,b.ok,fb⟩
  have ba : b ≤ a' := valueLe h hl.1.1 val mb (by
    intro n u v p q
    rw [pulseLayers hl p q ff nx xi ae']
    exact (fa n).1)
  have ab : a' ≤ b := fitsLe h fa (by
    intro n
    obtain ⟨u,p⟩ := layers h hl.1.1 f n
    obtain ⟨v,q⟩ := sumsExist h.zf p.trace
    rw [← pulseLayers hl p q ff nx xi ae']
    exact approxLe p q val mb)
  have e := le_antisymm ab ba
  subst b
  exact ⟨f,ff,ef,graphUnique h fb fa ▸ val⟩
end
end IU841.Link
