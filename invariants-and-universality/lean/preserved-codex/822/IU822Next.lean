import IU822Tree
import IU822Round

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb CodeChoice MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]

def certifiedMove (s G p a r n : M) : Prop :=
  nat n ∧ nat a ∧ ∀ x, binary x → agrees x r n → moveFits s G p a x

def moveLength (s G p r n : M) : Prop :=
  ∃ a, certifiedMove s G p a r n

def hasMove (s G p r : M) : Prop :=
  ∃ a n, certifiedMove s G p a r n

def firstMove (s G p a r n : M) : Prop :=
  certifiedMove s G p a r n ∧ (∀ m, mem m n → ¬moveLength s G p r m) ∧
    ∀ b, mem b a → ¬certifiedMove s G p b r n

def nextMove (s G p r a : M) : Prop :=
  (∃ n, firstMove s G p a r n) ∨ (¬hasMove s G p r ∧ zero a)

def nextEntry (s G r p q : M) : Prop :=
  ∃ a, orderedPair q p a ∧ nextMove s G p r a

def branchPlay (s G r z : M) : Prop :=
  baire z ∧ ∀ i, nat i → ∃ p a, prefixOf z p i ∧ app z i a ∧ nextMove s G p r a

def branchMember (s G D q : M) : Prop :=
  ∃ r z, orderedPair q r z ∧ mem r D ∧ branchPlay s G r z

def liveThrough (G r z i : M) : Prop :=
  ∀ p, prefixOf z p i → liveAt G p r

def pathStable (s G r z i : M) : Prop :=
  ∃ n, nat n ∧ ∀ x y, binary x → branchPlay s G x y → agrees x r n → agrees z y i

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb CodeChoice MeasureLimits OpenRead

theorem dcertifiedMove (s G p a r n : α) :
    Expressible (M := M) (fun valuation => certifiedMove (valuation s) (valuation G) (valuation p) (valuation a) (valuation r) (valuation n)) :=
  dand (dnat n) (dand (dnat a) (dall (dimp (dbinary (.inr ())) (dimp (dagrees (.inr ()) (.inl r) (.inl n)) (dmoveFits (.inl s) (.inl G) (.inl p) (.inl a) (.inr ()))))))

theorem dmoveLength (s G p r n : α) :
    Expressible (M := M) (fun valuation => moveLength (valuation s) (valuation G) (valuation p) (valuation r) (valuation n)) :=
  dex (dcertifiedMove (.inl s) (.inl G) (.inl p) (.inr ()) (.inl r) (.inl n))

theorem dhasMove (s G p r : α) :
    Expressible (M := M) (fun valuation => hasMove (valuation s) (valuation G) (valuation p) (valuation r)) :=
  dex (dex (dcertifiedMove (.inl (.inl s)) (.inl (.inl G)) (.inl (.inl p)) (.inl (.inr ())) (.inl (.inl r)) (.inr ())))

theorem dfirstMove (s G p a r n : α) :
    Expressible (M := M) (fun valuation => firstMove (valuation s) (valuation G) (valuation p) (valuation a) (valuation r) (valuation n)) :=
  dand (dcertifiedMove s G p a r n) (dand (dall (dimp (dmem (.inr ()) (.inl n)) (dnot (dmoveLength (.inl s) (.inl G) (.inl p) (.inl r) (.inr ()))))) (dall (dimp (dmem (.inr ()) (.inl a)) (dnot (dcertifiedMove (.inl s) (.inl G) (.inl p) (.inr ()) (.inl r) (.inl n))))))

theorem dnextMove (s G p r a : α) :
    Expressible (M := M) (fun valuation => nextMove (valuation s) (valuation G) (valuation p) (valuation r) (valuation a)) :=
  dor (dex (dfirstMove (.inl s) (.inl G) (.inl p) (.inl a) (.inl r) (.inr ()))) (dand (dnot (dhasMove s G p r)) (dzero a))

theorem dnextEntry (s G r p q : α) :
    Expressible (M := M) (fun valuation => nextEntry (valuation s) (valuation G) (valuation r) (valuation p) (valuation q)) :=
  dex (dand (dorderedPair (.inl q) (.inl p) (.inr ())) (dnextMove (.inl s) (.inl G) (.inl p) (.inl r) (.inr ())))

theorem dbranchPlay (s G r z : α) :
    Expressible (M := M) (fun valuation => branchPlay (valuation s) (valuation G) (valuation r) (valuation z)) :=
  dand (dbaire z) (dall (dimp (dnat (.inr ())) (dex (dex (dand (dprefixOf (.inl (.inl (.inl z))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl z))) (.inl (.inl (.inr ()))) (.inr ())) (dnextMove (.inl (.inl (.inl s))) (.inl (.inl (.inl G))) (.inl (.inr ())) (.inl (.inl (.inl r))) (.inr ()))))))))

theorem dbranchMember (s G D q : α) :
    Expressible (M := M) (fun valuation => branchMember (valuation s) (valuation G) (valuation D) (valuation q)) :=
  dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dand (dmem (.inl (.inr ())) (.inl (.inl D))) (dbranchPlay (.inl (.inl s)) (.inl (.inl G)) (.inl (.inr ())) (.inr ())))))

theorem dliveThrough (G r z i : α) :
    Expressible (M := M) (fun valuation => liveThrough (valuation G) (valuation r) (valuation z) (valuation i)) :=
  dall (dimp (dprefixOf (.inl z) (.inr ()) (.inl i)) (dliveAt (.inl G) (.inr ()) (.inl r)))

theorem dpathStable (s G r z i : α) :
    Expressible (M := M) (fun valuation => pathStable (valuation s) (valuation G) (valuation r) (valuation z) (valuation i)) :=
  dex (dand (dnat (.inr ())) (dall (dall (dimp (dbinary (.inl (.inr ()))) (dimp (dbranchPlay (.inl (.inl (.inl s))) (.inl (.inl (.inl G))) (.inl (.inr ())) (.inr ())) (dimp (dagrees (.inl (.inr ())) (.inl (.inl (.inl r))) (.inl (.inl (.inr ())))) (dagrees (.inl (.inl (.inl z))) (.inr ()) (.inl (.inl (.inl i))))))))))

end IU822Internal.Code

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code CodeChoice MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]

theorem certifiedMove.length {s G p a r n : M} (hr : certifiedMove s G p a r n) : nat n :=
  hr.1

theorem certifiedMove.move_nat {s G p a r n : M} (hr : certifiedMove s G p a r n) : nat a :=
  hr.2.1

theorem certifiedMove.locality {s G p a r n x : M} (hr : certifiedMove s G p a r n)
    (he : agrees x r n) : certifiedMove s G p a x n :=
  ⟨hr.1,hr.2.1,fun y hy hey => hr.2.2 y hy (agrees_trans hey he)⟩

theorem moveLength.length {s G p r n : M} (hr : moveLength s G p r n) : nat n := by
  obtain ⟨_,ha⟩ := hr
  exact ha.length

private theorem minMoveNatural (h : M ⊨ zf) (P : M → Prop)
    (hd : (Set.univ : Set M).Definable₁ L {m | P m}) (ht : ∀ m, P m → nat m)
    (he : ∃ m, P m) : ∃ m, P m ∧ ∀ j, mem j m → ¬P j := by
  obtain ⟨w,hw⟩ := zf_omega h
  obtain ⟨T,hT⟩ := zf_separation h w hd
  have hmem {m : M} (hm : P m) : mem m T :=
    (hT m).mpr ⟨(hw.mem_iff _).mpr (ht m hm),hm⟩
  obtain ⟨u,hu⟩ := he
  obtain ⟨m,hm,hmin⟩ := zf_foundation h T ⟨u,hmem hu⟩
  exact ⟨m,((hT m).mp hm).2,fun j hj hp => hmin j hj (hmem hp)⟩

theorem hasMove.least (h : M ⊨ zf) {s G p r : M} (hd : hasMove s G p r) :
    ∃ a n, firstMove s G p a r n := by
  have dl : (Set.univ : Set M).Definable₁ L {n | moveLength s G p r n} :=
    parameters (M := M) (n := 4) (k := 1)
      (dmoveLength (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0))
      ![s,G,p,r]
  obtain ⟨b,m,hb⟩ := hd
  obtain ⟨n,hn,hnmin⟩ := minMoveNatural h (moveLength s G p r) dl
    (fun _ hl => hl.length) ⟨m,b,hb⟩
  have dm : (Set.univ : Set M).Definable₁ L {a | certifiedMove s G p a r n} :=
    parameters (M := M) (n := 5) (k := 1)
      (dcertifiedMove (α := Fin 5 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inl 3) (.inl 4))
      ![s,G,p,r,n]
  obtain ⟨a,ha,hamin⟩ := minMoveNatural h (fun a => certifiedMove s G p a r n) dm
    (fun _ hr => hr.move_nat) hn
  exact ⟨a,n,ha,hnmin,hamin⟩

theorem firstMove.unique (h : M ⊨ zf) {s G p r a n b m : M}
    (ha : firstMove s G p a r n) (hb : firstMove s G p b r m) : a = b := by
  rcases compare_nat h ha.1.length hb.1.length with he | he | he
  · exact (ha.2.1 m he ⟨b,hb.1⟩).elim
  · subst m
    rcases compare_nat h ha.1.move_nat hb.1.move_nat with hba | hba | hba
    · exact (ha.2.2 b hba hb.1).elim
    · exact hba.symm
    · exact (hb.2.2 a hba ha.1).elim
  · exact (hb.2.1 n he ⟨a,ha.1⟩).elim

theorem firstMove.locality (h : M ⊨ zf) {s G p a r n x : M}
    (ha : firstMove s G p a r n) (he : agrees x r n) : firstMove s G p a x n := by
  refine ⟨ha.1.locality he,?_,fun b hba hb => ha.2.2 b hba (hb.locality (agrees_symm he))⟩
  rintro m hmn ⟨b,hb⟩
  have hem : agrees r x m :=
    agrees_shorten (agrees_symm he) (fun _ => ha.1.length.transitive h _ _ hmn)
  exact ha.2.1 m hmn ⟨b,hb.locality hem⟩

theorem nextMove.total (h : M ⊨ zf) (s G p r : M) : ∃! a, nextMove s G p r a := by
  by_cases hd : hasMove s G p r
  · obtain ⟨a,n,ha⟩ := hd.least h
    refine ⟨a,Or.inl ⟨n,ha⟩,?_⟩
    rintro b (⟨m,hb⟩ | ⟨hne,_⟩)
    · exact hb.unique h ha
    · exact (hne hd).elim
  · obtain ⟨a,ha⟩ := zf_empty h
    refine ⟨a,Or.inr ⟨hd,ha⟩,?_⟩
    rintro b (⟨m,hb⟩ | ⟨_,hb⟩)
    · exact (hd ⟨b,m,hb.1⟩).elim
    · exact zf_zero_unique h hb ha


theorem nextMove.typed (h : M ⊨ zf) {s G p r a : M} (ha : nextMove s G p r a) : nat a := by
  rcases ha with ⟨_,hn⟩|⟨_,hz⟩
  · exact hn.1.move_nat
  · exact zero.nat h hz

theorem nextMove.fits (h : M ⊨ zf) {s G p r a : M} (ha : nextMove s G p r a)
    (hg : enveloped s G) (hr : survives s G r) (hp : liveAt G p r) :
    moveFits s G p a r ∧ ∃ n, nat n ∧ ∀ x, agrees x r n → nextMove s G p x a := by
  rcases ha with ⟨n,hn⟩ | ⟨hne,_⟩
  · exact ⟨hn.1.2.2 r hr.1 (agrees_refl r n),n,hn.1.1,
      fun _ he => .inl ⟨n,hn.locality h he⟩⟩
  obtain ⟨b,hb⟩ := hr.2.2 p hp
  obtain ⟨_,hnb,m,hm,hlocal⟩ := hb.localAt h hg
  exact (hne ⟨b,m,hm,hnb,hlocal⟩).elim

theorem zf_branchPlay (h : M ⊨ zf) (s G r : M) : ∃ z, branchPlay s G r z := by
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨H,hH⟩ := histories h
  have hd : (Set.univ : Set M).Definable₂ L {q | nextEntry s G r q.1 q.2} :=
    parameters (M := M) (n := 3) (k := 2)
      (dnextEntry (α := Fin 3 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inr 1))
      ![s,G,r]
  obtain ⟨t,gt,et⟩ := replaceGraph h H W (fun p a => nextMove s G p r a) hd
    (fun p _ => nextMove.total h s G p r) (fun _ _ _ ha => (hW.mem_iff _).mpr (ha.typed h))
  have ht : strategy t := ⟨W,H,hW,hH,gt⟩
  obtain ⟨z,hz,h1,h2⟩ := zf_play h ht ht
  refine ⟨z,hz,fun i hi => ?_⟩
  obtain ⟨p,a,hp,ha,hza⟩ := DenseChoice.playAt h h1 h2 hi
  exact ⟨p,a,hp,hza,(et p a ((hH p).mpr ⟨i,hp.1⟩)).mp ha⟩

theorem branchPlay.live (h : M ⊨ zf) {s G r z : M} (hz : branchPlay s G r z)
    (hg : enveloped s G) (hr : survives s G r) :
    ∀ i, nat i → liveThrough G r z i := by
  have hd : (Set.univ : Set M).Definable₁ L {i | liveThrough G r z i} :=
    parameters (M := M) (n := 3) (k := 1)
      (dliveThrough (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![G,r,z]
  refine zf_induction h hd (fun i hi p hp => hr.2.1 p i hp.1 hi) ?_
  intro i j hi ih hij u hu
  obtain ⟨p,a,hp,hza,ha⟩ := hz.2 i hi
  obtain ⟨⟨y,x,w,i',j',q,l,V,hy,_,_,hyp,hya,hij',hq,hl,hV,hvr,_⟩,_⟩ :=
    ha.fits h hg hr (ih p hp)
  have ei := length_unique h hyp.1 hp.1
  subst i'
  have ej := zf_succ_unique h hij' hij
  subst j'
  have he : agrees y z j := by
    intro k hk
    rcases (hij k).mp hk with hki | rfl
    · exact fun v => (hyp.2 k hki v).symm.trans (hp.2 k hki v)
    · exact hy.sameAt hz.1 hya hza
  have eu := prefix_eq h he hq hu
  subst u
  exact ⟨l,V,hl,hV,hvr⟩

theorem branchPlay.follows (h : M ⊨ zf) {s G r z : M} (hz : branchPlay s G r z)
    (hg : enveloped s G) (hr : survives s G r) :
    followsI z s ∧ ∀ i, nat i → ∃ p a, prefixOf z p i ∧ app z i a ∧ moveFits s G p a r := by
  have hm : ∀ i, nat i → ∃ p a, prefixOf z p i ∧ app z i a ∧ moveFits s G p a r := by
    intro i hi
    obtain ⟨p,a,hp,hza,ha⟩ := hz.2 i hi
    exact ⟨p,a,hp,hza,(ha.fits h hg hr (hz.live h hg hr i hi p hp)).1⟩
  refine ⟨fun k hk => ?_,hm⟩
  obtain ⟨i,he⟩ := zf_add h hk hk
  obtain ⟨p,a,hp,hza,y,_,_,j,_,_,_,_,hy,hs,_,hyp,hya,_⟩ := hm i he.nat.2.2
  have ej := length_unique h hyp.1 hp.1
  subst j
  obtain ⟨i',q,b,he',hq,hb,hyb⟩ := hs k hk
  have ei := zf_add_unique h he' he
  subst i'
  have eq := prefix_eq h (agrees_refl y i) hq hyp
  subst q
  obtain ⟨_,_,gy⟩ := hy
  have eb := app_unique gy hyb hya
  subst b
  exact ⟨i,p,a,he,hp,hb,hza⟩

theorem branchPlay.stable (h : M ⊨ zf) {s G r z : M} (hz : branchPlay s G r z)
    (hg : enveloped s G) (hr : survives s G r) :
    ∀ i, nat i → pathStable s G r z i := by
  have hd : (Set.univ : Set M).Definable₁ L {i | pathStable s G r z i} :=
    parameters (M := M) (n := 4) (k := 1)
      (dpathStable (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0)) ![s,G,r,z]
  refine zf_induction h hd ?_ ?_
  · exact fun o ho => ⟨o,ho.nat h,fun _ _ _ _ _ i hi => (ho i hi).elim⟩
  intro i j hi ih hij
  obtain ⟨m,hm,he⟩ := show pathStable s G r z i from ih
  obtain ⟨p,a,hp,hza,ha⟩ := hz.2 i hi
  obtain ⟨n,hn,hc⟩ := (ha.fits h hg hr (hz.live h hg hr i hi p hp)).2
  obtain ⟨l,hl,hml,hnl⟩ := DenseChoice.above h hm hn
  refine ⟨l,hl,?_⟩
  intro x y hx hy hxr
  have he' := he x y hx hy (agrees_shorten hxr (fun k hk => hl.transitive h m k hml hk))
  obtain ⟨q,b,hq,hyb,hb⟩ := hy.2 i hi
  have eq := prefix_eq h he' hp hq
  subst q
  have eb := (nextMove.total h s G p x).unique hb
    (hc x (agrees_shorten hxr (fun k hk => hl.transitive h n k hnl hk)))
  subst b
  intro k hk
  rcases (hij k).mp hk with hki|rfl
  · exact he' k hki
  · exact hz.1.sameAt hy.1 hza hyb

theorem zf_branchRelation (h : M ⊨ zf) (s G D : M) :
    ∃ T, ∀ r z, app T r z ↔ mem r D ∧ branchPlay s G r z := by
  obtain ⟨C,hC⟩ := zf_baireCarrier h
  obtain ⟨B,hB⟩ := zf_productBound h D C
  have hd : (Set.univ : Set M).Definable₁ L {q | branchMember s G D q} :=
    parameters (M := M) (n := 3) (k := 1)
      (dbranchMember (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![s,G,D]
  obtain ⟨T,hT⟩ := zf_separation h B hd
  refine ⟨T,fun r z => ⟨?_,?_⟩⟩
  · rintro ⟨q,hq,hqt⟩
    obtain ⟨_,r',z',hq',hr,hz⟩ := (hT q).mp hqt
    obtain ⟨rfl,rfl⟩ := IU822Internal.orderedPair_inj hq hq'
    exact ⟨hr,hz⟩
  · rintro ⟨hr,hz⟩
    obtain ⟨q,hq⟩ := zf_orderedPair h r z
    exact ⟨q,hq,(hT q).mpr ⟨hB q r z hr ((hC z).mpr hz.1) hq,r,z,hq,hr,hz⟩⟩

end IU822Internal
