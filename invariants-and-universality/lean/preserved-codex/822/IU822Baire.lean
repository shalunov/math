import IU822Blocks
import IU822Play
import IU822RealChoice

/-! Internal Baire category for countably many dense open requirements in §8.2.2.
We use a definable strategy on natural histories to choose successively
longer blocks landing inside the given dense open sets. The strategy is
played against itself. In particular all lengths and recursion indices
are the naturals of the model. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb StrategyCoding Oracle OpenRead
universe u
variable {M : Type u} [L.Structure M]

namespace DenseChoice

def filled (p n i b : M) : Prop :=
  ((mem i n) ∧ (app p i b)) ∨ ((¬ (mem i n)) ∧ (zero b))

theorem dfilled {α : Type} (p n i b : α) :
    Expressible (M := M) (fun valuation => filled (valuation p) (valuation n) (valuation i) (valuation b)) :=
  dor (dand (dmem i n) (dapp p i b)) (dand (dnot (dmem i n)) (dzero b))

def filledPair (p n i q : M) : Prop :=
  ∃ b, (orderedPair q i b) ∧ (filled p n i b)

theorem dfilledPair {α : Type} (p n i q : α) :
    Expressible (M := M) (fun valuation => filledPair (valuation p) (valuation n) (valuation i) (valuation q)) :=
  dex (dand (dorderedPair (.inl q) (.inl i) (.inr ())) (dfilled (.inl p) (.inl n) (.inl i) (.inr ())))

end DenseChoice
open DenseChoice

theorem shortBits.extend (h : M ⊨ zf) {p n : M} (hp : shortBits p n) :
    ∃ r, binary r ∧ prefixOf r p n := by
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨T,hT⟩ := zf_isTwo h
  have hd : (Set.univ : Set M).Definable₂ L {q | filledPair p n q.1 q.2} :=
    parameters (M := M) (n := 2) (k := 2)
      (dfilledPair (α := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0) (.inr 1)) ![p,n]
  have ht : ∀ i, mem i W → ∃! b, filled p n i b := by
    intro i _
    by_cases hi : mem i n
    · obtain ⟨b,hb,hu⟩ := hp.at_index hi
      refine ⟨b,Or.inl ⟨hi,hb⟩,?_⟩
      rintro a (⟨_,ha⟩ | ⟨hne,_⟩)
      · exact hu a ha
      · exact (hne hi).elim
    · obtain ⟨b,hb⟩ := zf_empty h
      refine ⟨b,Or.inr ⟨hi,hb⟩,?_⟩
      rintro a (⟨hmi,_⟩ | ⟨_,ha⟩)
      · exact (hi hmi).elim
      · exact zf_zero_unique h ha hb
  obtain ⟨r,gr,er⟩ := CodeChoice.replaceGraph h W T (filled p n) hd ht (by
    intro i b _ hb
    apply (hT _).mpr
    rcases hb with ⟨_,ha⟩ | ⟨_,hz⟩
    · exact hp.2 _ _ ha
    · exact Or.inl hz)
  refine ⟨r,⟨W,T,hW,hT,gr⟩,hp.1,?_⟩
  intro i hi b
  rw [er i b ((hW.mem_iff i).mpr (hp.length.mem_nat h i hi))]
  refine ⟨fun hb => Or.inl ⟨hi,hb⟩,?_⟩
  rintro (⟨_,hb⟩ | ⟨hne,_⟩)
  · exact hb
  · exact (hne hi).elim

namespace DenseChoice
open JoinProof

def settles (U p m : M) : Prop :=
  ∀ y, (binary y) → ((prefixOf y p m) → (mem y U))

theorem dsettles {α : Type} (U p m : α) :
    Expressible (M := M) (fun valuation => settles (valuation U) (valuation p) (valuation m)) :=
  dall (dimp (dbinary (.inr ())) (dimp (dprefixOf (.inr ()) (.inl p) (.inl m)) (dmem (.inr ()) (.inl U))))

def starts (r n i p m : M) : Prop :=
  (zero i) → ((mem n m) ∧ (agrees p r n))

theorem dstarts {α : Type} (r n i p m : α) :
    Expressible (M := M) (fun valuation => starts (valuation r) (valuation n) (valuation i) (valuation p) (valuation m)) :=
  dimp (dzero i) (dand (dmem n m) (dagrees p r n))

def extendsPast (a i p m : M) : Prop :=
  ∀ j, (nat j) → ((succ j i) → (∀ q d c, (blockAt a j q d c) → (longer q d p m)))

theorem dextendsPast {α : Type} (a i p m : α) :
    Expressible (M := M) (fun valuation => extendsPast (valuation a) (valuation i) (valuation p) (valuation m)) :=
  dall (dimp (dnat (.inr ())) (dimp (dsucc (.inr ()) (.inl i)) (dall (dall (dall (dimp (dblockAt (.inl (.inl (.inl (.inl a)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dlonger (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inl (.inl (.inl (.inl p)))) (.inl (.inl (.inl (.inl m)))))))))))

def admissible (F r n a t : M) : Prop :=
  ∃ i U p m b k, (history a i) ∧ ((app F i U) ∧ ((shortBits p m) ∧ ((mem i m) ∧ ((bit b) ∧ ((enc p k) ∧ ((pairCode k b t) ∧ ((settles U p m) ∧ ((starts r n i p m) ∧ (extendsPast a i p m)))))))))

theorem dadmissible {α : Type} (F r n a t : α) :
    Expressible (M := M) (fun valuation => admissible (valuation F) (valuation r) (valuation n) (valuation a) (valuation t)) :=
  dex (dex (dex (dex (dex (dex (dand (dhistory (.inl (.inl (.inl (.inl (.inl (.inl a)))))) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl F)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dshortBits (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dmem (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inr ())))) (dand (dbit (.inl (.inr ()))) (dand (denc (.inl (.inl (.inl (.inr ())))) (.inr ())) (dand (dpairCode (.inr ()) (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl t))))))) (dand (dsettles (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dstarts (.inl (.inl (.inl (.inl (.inl (.inl r)))))) (.inl (.inl (.inl (.inl (.inl (.inl n)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dextendsPast (.inl (.inl (.inl (.inl (.inl (.inl a)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))))))))))))))))))

def firstCode (F r n a t : M) : Prop :=
  (admissible F r n a t) ∧ (∀ u, (mem u t) → (¬ (admissible F r n a u)))

theorem dfirstCode {α : Type} (F r n a t : α) :
    Expressible (M := M) (fun valuation => firstCode (valuation F) (valuation r) (valuation n) (valuation a) (valuation t)) :=
  dand (dadmissible F r n a t) (dall (dimp (dmem (.inr ()) (.inl t)) (dnot (dadmissible (.inl F) (.inl r) (.inl n) (.inl a) (.inr ())))))

def firstGraph (F r n a w : M) : Prop :=
  ∃ t, (orderedPair w a t) ∧ (firstCode F r n a t)

theorem dfirstGraph {α : Type} (F r n a w : α) :
    Expressible (M := M) (fun valuation => firstGraph (valuation F) (valuation r) (valuation n) (valuation a) (valuation w)) :=
  dex (dand (dorderedPair (.inl w) (.inl a) (.inr ())) (dfirstCode (.inl F) (.inl r) (.inl n) (.inl a) (.inr ())))

theorem above (h : M ⊨ zf) {i j : M} (hi : nat i) (hj : nat j) :
    ∃ k, nat k ∧ mem i k ∧ mem j k := by
  rcases compare_nat h hi hj with hji | hji | hji
  · obtain ⟨k,hk⟩ := zf_succ h i
    exact ⟨k,hi.succ h hk,hk.self,(hk j).mpr (Or.inl hji)⟩
  · subst j
    obtain ⟨k,hk⟩ := zf_succ h i
    exact ⟨k,hi.succ h hk,hk.self,hk.self⟩
  · obtain ⟨k,hk⟩ := zf_succ h j
    exact ⟨k,hj.succ h hk,(hk i).mpr (Or.inl hji),hk.self⟩

theorem refinement (h : M ⊨ zf) {i U r n : M} (hi : nat i) (hu : denseOpen U)
    (hr : binary r) (hn : nat n) :
    ∃ p m, shortBits p m ∧ mem i m ∧ settles U p m ∧ mem n m ∧ agrees p r n := by
  obtain ⟨x,l,hx,hl,hnl,hxr,hfull⟩ := hu.2 r n hr hn
  obtain ⟨m,hm,him,hlm⟩ := above h hi hl
  have hnm : mem n m := hnl.elim (fun e => e ▸ hlm) (hm.transitive h l n hlm)
  obtain ⟨p,hp,_⟩ := zf_playPrefix h (hx.baire h) hm
  have hb : shortBits p m := by
    obtain ⟨_,_,_,ht,gx⟩ := hx
    obtain ⟨_,_,_,gp⟩ := hp.1
    exact ⟨hp.1,fun j b hpb =>
      (ht b).mp (app_typed gx ((hp.2 j (app_typed gp hpb).1 b).mp hpb)).2⟩
  refine ⟨p,m,hb,him,?_,hnm,?_⟩
  · intro y hy hyp
    refine hfull y hy ?_
    intro j hj b
    have hjm := hm.transitive h l j hlm hj
    exact (hyp.2 j hjm b).symm.trans (hp.2 j hjm b)
  · intro j hj b
    exact (hp.2 j (hm.transitive h n j hnm hj) b).trans (hxr j hj b)

theorem chooseBlock (h : M ⊨ zf) {r n U a i : M} (hr : binary r) (hn : nat n)
    (hu : denseOpen U) (ha : history a i) :
    ∃ p m, shortBits p m ∧ mem i m ∧ settles U p m ∧
      starts r n i p m ∧ extendsPast a i p m := by
  obtain ⟨w,hw,hwi,ga⟩ := ha
  have hi : nat i := ⟨w,hw,hwi⟩
  by_cases hex : ∃ j q d c, nat j ∧ succ j i ∧ blockAt a j q d c
  · obtain ⟨j,q,d,c,_,hji,hq⟩ := hex
    obtain ⟨y,hy,hyq⟩ := hq.1.extend h
    obtain ⟨p,m,hp,him,hset,hdm,hpy⟩ := refinement h hi hu hy hq.1.length
    refine ⟨p,m,hp,him,hset,fun hi0 => (hi0 j hji.self).elim,?_⟩
    intro j' _ hji' q' d' c' hq'
    have ej := succ_injective h hji' hji
    subst j'
    obtain ⟨k,u,he,hu',hat⟩ := hq.2.2.2
    obtain ⟨l,v,he',hv',hat'⟩ := hq'.2.2.2
    have eu := app_unique ga hat' hat
    subst v
    obtain ⟨rfl,_⟩ := hu'.inj h hv'
    have eq := he'.inj h he
    subst q'
    have ed := history_length h hq'.1.1 hq.1.1
    subst d'
    exact ⟨hdm,fun t ht b => (hyq.2 t ht b).trans (hpy t ht b).symm⟩
  · obtain ⟨p,m,hp,him,hset,hnm,hpr⟩ := refinement h hi hu hr hn
    exact ⟨p,m,hp,him,hset,fun _ => ⟨hnm,hpr⟩,
      fun j hj hji q d c hq => (hex ⟨j,q,d,c,hj,hji,hq⟩).elim⟩

theorem available (h : M ⊨ zf) {F D r n a i : M} (hf : sequenceIn F D)
    (hd : ∀ j U, nat j → app F j U → denseOpen U) (hr : binary r) (hn : nat n)
    (ha : history a i) : ∃ t, admissible F r n a t := by
  obtain ⟨W,hW,gF⟩ := hf
  have hi : nat i := by
    obtain ⟨w,hw,hwi,_⟩ := ha
    exact ⟨w,hw,hwi⟩
  obtain ⟨U,hU,_⟩ := gF.2 i ((hW.mem_iff _).mpr hi)
  obtain ⟨p,m,hp,him,hset,hstart,hpast⟩ := chooseBlock h hr hn (hd i U hi hU) ha
  obtain ⟨k,hk,_⟩ := enc_total h hp.1
  obtain ⟨b,hb⟩ := zf_empty h
  obtain ⟨t,ht⟩ := pairCode_total h hk.nat (zero.nat h hb)
  exact ⟨t,i,U,p,m,b,k,ha,hU,hp,him,Or.inl hb,hk,ht,hset,hstart,hpast⟩

theorem admissible.typed {F r n a t : M} (ht : admissible F r n a t) : nat t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hpair,_⟩ := ht
  exact hpair.2.2.1

theorem first_available (h : M ⊨ zf) {F r n a : M}
    (he : ∃ t, admissible F r n a t) : ∃! t, firstCode F r n a t := by
  obtain ⟨w,hw⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₁ L {t | admissible F r n a t} :=
    parameters (M := M) (n := 4) (k := 1)
      (dadmissible (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0))
      ![F,r,n,a]
  obtain ⟨T,hT⟩ := zf_separation h w hd
  have hmem {t : M} (ht : admissible F r n a t) : mem t T :=
    (hT t).mpr ⟨(hw.mem_iff _).mpr ht.typed,ht⟩
  obtain ⟨v,hv⟩ := he
  obtain ⟨t,ht,hmin⟩ := zf_foundation h T ⟨v,hmem hv⟩
  have hot : admissible F r n a t := ((hT t).mp ht).2
  refine ⟨t,⟨hot,fun u hut hu => hmin u hut (hmem hu)⟩,?_⟩
  intro u hu
  rcases compare_nat h hot.typed hu.1.typed with he | he | he
  · exact (hmin u he (hmem hu.1)).elim
  · exact he
  · exact (hu.2 t he hot).elim

theorem strategy_exists (h : M ⊨ zf) {F D r n : M} (hf : sequenceIn F D)
    (hd : ∀ i U, nat i → app F i U → denseOpen U) (hr : binary r) (hn : nat n) :
    ∃ s, strategy s ∧ ∀ a t, app s a t → admissible F r n a t := by
  obtain ⟨w,hw⟩ := zf_omega h
  obtain ⟨H,hH⟩ := CodeChoice.histories h
  have hdef : (Set.univ : Set M).Definable₂ L {q | firstGraph F r n q.1 q.2} :=
    parameters (M := M) (n := 3) (k := 2)
      (dfirstGraph (α := Fin 3 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inr 1))
      ![F,r,n]
  have ht : ∀ a, mem a H → ∃! t, firstCode F r n a t := by
    intro a ha
    obtain ⟨_,hai⟩ := (hH a).mp ha
    exact first_available h (available h hf hd hr hn hai)
  obtain ⟨s,gs,es⟩ := CodeChoice.replaceGraph h H w (firstCode F r n) hdef ht
    (fun _ _ _ hft => (hw.mem_iff _).mpr hft.1.typed)
  exact ⟨s,⟨w,H,hw,hH,gs⟩,fun a t hat => ((es a t (app_typed gs hat).1).mp hat).1⟩

theorem playAt (h : M ⊨ zf) {z s i : M} (hI : followsI z s) (hII : followsII z s)
    (hi : nat i) : ∃ a t, prefixOf z a i ∧ app s a t ∧ app z i t := by
  obtain ⟨k,⟨e,he,hei⟩,_⟩ := position_unique h hi
  rcases hei with hei | hei
  · subst i
    obtain ⟨l,a,t,hl,ha,ht,hz⟩ := hI k he.nat.1
    have el := zf_add_unique h hl he
    subst l
    exact ⟨a,t,ha,ht,hz⟩
  · obtain ⟨l,j,a,t,hl,hlj,ha,ht,hz⟩ := hII k he.nat.1
    have el := zf_add_unique h hl he
    subst l
    have ej := zf_succ_unique h hlj hei
    subst j
    exact ⟨a,t,ha,ht,hz⟩

theorem blocks (h : M ⊨ zf) {F r n z s : M}
    (hs : ∀ a t, app s a t → admissible F r n a t)
    (hI : followsI z s) (hII : followsII z s) (i : M) (hi : nat i) :
    ∃ U p m b, app F i U ∧ blockAt z i p m b ∧
      settles U p m ∧ starts r n i p m ∧ extendsPast z i p m := by
  obtain ⟨a,t,ha,ht,hz⟩ := playAt h hI hII hi
  obtain ⟨j,U,p,m,b,k,hj,hU,hp,hjm,hb,hk,hkt,hset,hstart,hpast⟩ := hs a t ht
  have ej := history_length h hj ha.1
  subst j
  refine ⟨U,p,m,b,hU,⟨hp,hjm,hb,k,t,hk,hkt,hz⟩,hset,hstart,?_⟩
  intro j hj hji q d c hq
  obtain ⟨l,u,hl,hu,hzu⟩ := hq.2.2.2
  exact hpast j hj hji q d c ⟨hq.1,hq.2.1,hq.2.2.1,l,u,hl,hu,
    (ha.2 j hji.self u).mpr hzu⟩

theorem meeting (h : M ⊨ zf) {F D r n z : M} (hf : sequenceIn F D)
    (hz : baire z)
    (hb : ∀ i, nat i → ∃ U p m b, app F i U ∧ blockAt z i p m b ∧
      settles U p m ∧ starts r n i p m ∧ extendsPast z i p m) :
    ∃ x, binary x ∧ agrees x r n ∧ ∀ i U, nat i → app F i U → mem x U := by
  have hl : legal z := by
    intro i hi
    obtain ⟨_,p,m,b,_,hp,_,_,hpast⟩ := hb i hi
    refine ⟨p,m,b,hp,?_⟩
    intro j hj hji
    obtain ⟨_,q,d,c,_,hq,_⟩ := hb j hj
    exact ⟨q,d,c,hq,hpast j hj hji q d c hq⟩
  obtain ⟨x,_,hx,_,hwrite,_⟩ := hl.outcome h hz
  have hreq (i : M) (hi : nat i) :
      ∃ U, app F i U ∧ mem x U ∧ (zero i → agrees x r n) := by
    obtain ⟨U,p,m,b,hU,hp,hset,hstart,_⟩ := hb i hi
    obtain ⟨q,d,c,hq,hxq⟩ := hwrite i hi
    obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hp hq
    refine ⟨U,hU,hset x hx hxq,?_⟩
    intro hi0 j hj a
    obtain ⟨hnm,hpr⟩ := hstart hi0
    exact (hxq.2 j (hp.1.length.transitive h n j hnm hj) a).symm.trans (hpr j hj a)
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨_,_,_,h0⟩ := hreq o (zero.nat h ho)
  refine ⟨x,hx,h0 ho,?_⟩
  intro i U hi hU
  obtain ⟨_,_,gF⟩ := hf
  obtain ⟨V,hV,hxV,_⟩ := hreq i hi
  have heq := app_unique gF hV hU
  exact heq ▸ hxV

end DenseChoice

/-- Every internal sequence of dense open sets has a common point
in each specified basic cylinder, using only the first-order ZF theory. -/
theorem zf_meet_dense (h : M ⊨ zf) {F D r n : M} (hf : sequenceIn F D)
    (hd : ∀ i U, nat i → app F i U → denseOpen U) (hr : binary r) (hn : nat n) :
    ∃ x, binary x ∧ agrees x r n ∧ ∀ i U, nat i → app F i U → mem x U := by
  obtain ⟨s,hs,hs'⟩ := DenseChoice.strategy_exists h hf hd hr hn
  obtain ⟨z,hz,hI,hII⟩ := zf_play h hs hs
  exact DenseChoice.meeting h hf hz (DenseChoice.blocks h hs' hI hII)

end IU822Internal
