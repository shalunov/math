import IU844Couple
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D F G r t p q i j n k x d m H S Z f g : M} {first : Prop}
set_option maxHeartbeats 23000000
set_option maxRecDepth 7000

theorem Wins.plan (win : Wins w Z S first) (zf : ZF M) (hw : Omega w)
    {R : M → M → Prop} (dR : Internal₂ R)
    (rng : ∀ j k, R j k → k ∈ᵐ w ∧ ¬ (Even w j ↔ first))
    (un : ∀ j k l, R j k → R j l → k = l) :
    ∃ p, Maps p w w ∧ Follows w S p first ∧ ∀ j k, j ∈ᵐ w → R j k → App p j k := by
  obtain ⟨z,_,zw⟩ := hw.1.1
  let P := fun j k => R j k ∨ (k = z ∧ ¬ ∃ l, R j l)
  have dP : Internal₂ P := by
    intro α a b ha hb
    unfold P
    repeat' first | apply dR | in_step
  have tt : ∀ j, j ∈ᵐ w → ∃! k, k ∈ᵐ w ∧ P j k := by
    intro j _
    by_cases h : ∃ l, R j l
    · obtain ⟨l,hl⟩ := h
      exact ⟨l,⟨(rng j l hl).1,.inl hl⟩,fun _ p =>
        un j _ l (p.2.resolve_right (fun a => a.2 ⟨l,hl⟩)) hl⟩
    · exact ⟨z,⟨zw,.inr ⟨rfl,h⟩⟩,fun _ p => (p.2.resolve_left (fun a => h ⟨_,a⟩)).1⟩
  obtain ⟨p,hp,_⟩ := win.respond zf hw dP tt
  refine ⟨p,hp.1,hp.follows win,?_⟩
  intro j k jw r
  obtain ⟨l,pl⟩ := hp.1.1.total jw
  have h := hp.opponent zf hw jw (rng j k r).2 pl
  exact un j l k (h.resolve_right (fun a => a.2 ⟨k,r⟩)) r ▸ pl

theorem Wins.feed (win : Wins w Z S False) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (mf : Maps f w w) :
    ∃ p, Maps p w w ∧ Follows w S p False ∧ Demands D f p := by
  let R := fun j k => ∃ i, App D i j ∧ App f i k
  have dr : Internal₂ R := by
    intro α x y hx hy
    unfold R
    inside
  have rng : ∀ j k, R j k → k ∈ᵐ w ∧ ¬ (Even w j ↔ False) := by
    rintro j k ⟨i,di,fi⟩
    exact ⟨mf.2 i k (mf.1.domain fi) fi,fun h => h.mp (hd.even zf hw di)⟩
  have un : ∀ j k l, R j k → R j l → k = l := by
    rintro j k l ⟨i,di,fi⟩ ⟨a,da,fa⟩
    obtain rfl := hd.injective zf hw i a j di da
    exact mf.1.unique fi fa
  obtain ⟨p,mp,fl,read⟩ := win.plan zf hw dr rng un
  exact ⟨p,mp,fl,fun i j k di fi => read j k
    (hd.1.2 i j (hd.1.1.domain di) di) ⟨i,di,fi⟩⟩

theorem Wins.send (win : Wins w Z S True) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (mf : Maps F w w) (mr : Maps r w w) :
    ∃ p, Maps p w w ∧ Follows w S p True ∧ Answers w D p F r := by
  let R := fun j l => ∃ n i e a, App D n i ∧ Succ i j ∧ App F n e ∧ App r n a ∧ PairCode w D e a l
  have dr : Internal₂ R := by
    intro α x y hx hy
    unfold R
    repeat' first | apply FO.succ | apply FO.pairCode | in_step
  have rng : ∀ j k, R j k → k ∈ᵐ w ∧ ¬ (Even w j ↔ True) := by
    rintro j k ⟨n,i,_,_,di,s,_,_,p⟩
    exact ⟨p.value,fun h => hd.odd zf hw di s (h.mpr trivial)⟩
  have un : ∀ j k l, R j k → R j l → k = l := by
    rintro j k l ⟨n,i,e,a,di,s,fe,ra,p⟩ ⟨m,h,e',a',dh,s',fe',ra',p'⟩
    obtain rfl := zf.succInject s s'
    obtain rfl := hd.injective zf hw n m i di dh
    obtain rfl := mf.1.unique fe fe'
    obtain rfl := mr.1.unique ra ra'
    have nw := hd.1.1.domain di
    exact (hd.pairTotal zf hw (mf.2 n e nw fe) (mr.2 n a nw ra)).unique p p'
  obtain ⟨p,mp,fl,read⟩ := win.plan zf hw dr rng un
  refine ⟨p,mp,fl,?_⟩
  intro n nw
  obtain ⟨i,di⟩ := hd.1.1.total nw
  obtain ⟨j,s,jw⟩ := hw.1.2 i (hd.1.2 n i nw di)
  obtain ⟨e,fe⟩ := mf.1.total nw
  obtain ⟨a,ra⟩ := mr.1.total nw
  obtain ⟨l,pl,_⟩ := hd.pairTotal zf hw (mf.2 n e nw fe) (mr.2 n a nw ra)
  exact ⟨i,j,e,a,l,di,s,fe,ra,pl,read j l jw ⟨n,i,e,a,di,s,fe,ra,pl⟩⟩

theorem FO.follows (w S : M) (first : Prop) : Internal₁ (fun p => Follows w S p first) := by
  intro α x hx
  have d : Internal₁ (fun i => Even w i ↔ first) := FO.turn w first
  unfold Follows
  repeat' first | apply d | apply FO.maps | apply FO.pref | in_step

theorem ZF.extendNat (zf : ZF M) (hw : Omega w) (mn : Maps f n w) (nw : n ∈ᵐ w) :
    ∃ g, Maps g w w ∧ PrefixEq f g n := by
  obtain ⟨u,gu,spec⟩ := zf.constant w n
  have mu : Maps u w w := ⟨gu,fun _ _ _ h => ((spec _ _).1 h).2.symm ▸ nw⟩
  obtain ⟨v,mv,eq,_⟩ := zf.fill (j := n) mu (w := n) mn (.refl n) (zf.natSub hw nw)
  exact ⟨v,mv,eq⟩

end IU844
