import IU822Decode
import IU822Join

namespace IU822Internal
open FirstOrder FirstOrder.Language
universe u
variable {M : Type u} [L.Structure M]

def turn (s t i p b : M) : Prop :=
  ∃ k e, add k k e ∧ ((e = i ∧ app s p b) ∨ (succ e i ∧ app t p b))

def played (s t z n : M) : Prop :=
  history z n ∧ ∀ i, mem i n → ∃ p b, prefixOf z p i ∧ turn s t i p b ∧ app z i b

def hasPlay (s t n : M) : Prop := ∃ z, played s t z n

def compatible (s t i : M) : Prop :=
  ∀ n m z y, played s t z n → played s t y m →
    mem i n → mem i m → ∀ b, app z i b ↔ app y i b

def actualMove (s t i b : M) : Prop :=
  ∃ n z, played s t z n ∧ mem i n ∧ app z i b

def playPair (s t q : M) : Prop :=
  ∃ i b, orderedPair q i b ∧ actualMove s t i b

def before (s t i : M) : Prop := ∀ j, mem j i → compatible s t j

end IU822Internal

namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]


theorem dturn (s t i p b : α) :
    Expressible (M := M) (fun valuation => turn (valuation s) (valuation t) (valuation i) (valuation p) (valuation b)) :=
  dex (dex (dand (dadd (.inl (.inr ())) (.inl (.inr ())) (.inr ())) (dor (dand (deq (.inr ()) (.inl (.inl i))) (dapp (.inl (.inl s)) (.inl (.inl p)) (.inl (.inl b)))) (dand (dsucc (.inr ()) (.inl (.inl i))) (dapp (.inl (.inl t)) (.inl (.inl p)) (.inl (.inl b)))))))

theorem dplayed (s t z n : α) :
    Expressible (M := M) (fun valuation => played (valuation s) (valuation t) (valuation z) (valuation n)) :=
  dand (dhistory z n) (dall (dimp (dmem (.inr ()) (.inl n)) (dex (dex (dand (dprefixOf (.inl (.inl (.inl z))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (dand (dturn (.inl (.inl (.inl s))) (.inl (.inl (.inl t))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl z))) (.inl (.inl (.inr ()))) (.inr ()))))))))

theorem dhasPlay (s t n : α) :
    Expressible (M := M) (fun valuation => hasPlay (valuation s) (valuation t) (valuation n)) :=
  dex (dplayed (.inl s) (.inl t) (.inr ()) (.inl n))

theorem dcompatible (s t i : α) :
    Expressible (M := M) (fun valuation => compatible (valuation s) (valuation t) (valuation i)) :=
  dall (dall (dall (dall (dimp (dplayed (.inl (.inl (.inl (.inl s)))) (.inl (.inl (.inl (.inl t)))) (.inl (.inr ())) (.inl (.inl (.inl (.inr ()))))) (dimp (dplayed (.inl (.inl (.inl (.inl s)))) (.inl (.inl (.inl (.inl t)))) (.inr ()) (.inl (.inl (.inr ())))) (dimp (dmem (.inl (.inl (.inl (.inl i)))) (.inl (.inl (.inl (.inr ()))))) (dimp (dmem (.inl (.inl (.inl (.inl i)))) (.inl (.inl (.inr ())))) (dall (diff (dapp (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inl (.inl i))))) (.inr ())) (dapp (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl i))))) (.inr ())))))))))))

theorem dactualMove (s t i b : α) :
    Expressible (M := M) (fun valuation => actualMove (valuation s) (valuation t) (valuation i) (valuation b)) :=
  dex (dex (dand (dplayed (.inl (.inl s)) (.inl (.inl t)) (.inr ()) (.inl (.inr ()))) (dand (dmem (.inl (.inl i)) (.inl (.inr ()))) (dapp (.inr ()) (.inl (.inl i)) (.inl (.inl b))))))

theorem dplayPair (s t q : α) :
    Expressible (M := M) (fun valuation => playPair (valuation s) (valuation t) (valuation q)) :=
  dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dactualMove (.inl (.inl s)) (.inl (.inl t)) (.inl (.inr ())) (.inr ()))))

theorem dbefore (s t i : α) :
    Expressible (M := M) (fun valuation => before (valuation s) (valuation t) (valuation i)) :=
  dall (dimp (dmem (.inr ()) (.inl i)) (dcompatible (.inl s) (.inl t) (.inr ())))

end IU822Internal.Code


namespace IU822Internal
open FirstOrder FirstOrder.Language Code JoinProof
universe u
variable {M : Type u} [L.Structure M]

theorem strategy.eval {s p n : M} (hs : strategy s) (hp : history p n) :
    ∃! b, app s p b := by
  obtain ⟨w,D,_,hD,g⟩ := hs
  exact g.2 p ((hD p).mpr ⟨n,hp⟩)

theorem strategy.output {s p b : M} (hs : strategy s) (hb : app s p b) : nat b := by
  obtain ⟨w,_,hw,_,g⟩ := hs
  exact (hw.mem_iff _).mp (app_typed g hb).2

theorem turn.total (h : M ⊨ zf) {s t i p : M} (hs : strategy s) (ht : strategy t)
    (hi : nat i) (hp : history p i) : ∃! b, turn s t i p b := by
  obtain ⟨k,⟨e,he,hd⟩,_⟩ := position_unique h hi
  have eqk {m f : M} (hm : add m m f) (hf : f = i ∨ succ f i) : f = e := by
    have hmk := (position_unique h hi).unique (y₁ := m) (y₂ := k)
      ⟨f,hm,hf⟩ ⟨e,he,hd⟩
    subst m
    exact zf_add_unique h hm he
  rcases hd with h1 | h2
  · obtain ⟨b,hb,hbu⟩ := hs.eval hp
    refine ⟨b,⟨k,e,he,Or.inl ⟨h1,hb⟩⟩,?_⟩
    rintro c ⟨m,f,hm,hc⟩
    have hfe := eqk hm (hc.imp And.left And.left)
    subst f
    rcases hc with ha | ha
    · exact hbu c ha.2
    · exact (zf_no_mem_self h i (h1 ▸ ha.1.self)).elim
  · obtain ⟨b,hb,hbu⟩ := ht.eval hp
    refine ⟨b,⟨k,e,he,Or.inr ⟨h2,hb⟩⟩,?_⟩
    rintro c ⟨m,f,hm,hc⟩
    have hfe := eqk hm (hc.imp And.left And.left)
    subst f
    rcases hc with ha | ha
    · exact (zf_no_mem_self h i (ha.1 ▸ h2.self)).elim
    · exact hbu c ha.2

theorem turn.output {s t i p b : M} (hs : strategy s) (ht : strategy t)
    (hb : turn s t i p b) : nat b := by
  obtain ⟨_,_,_,hb | hb⟩ := hb
  · exact hs.output hb.2
  · exact ht.output hb.2

theorem graph.mono_agreement {z y d a c f : M} (gz : graph z d a) (gy : graph y c f)
    (keep : ∀ i b, app z i b → app y i b) {i : M} (hi : mem i d) (b : M) :
    app z i b ↔ app y i b := by
  refine ⟨keep i b,fun hy => ?_⟩
  obtain ⟨b',hb',_⟩ := gz.2 i hi
  exact app_unique gy (keep _ _ hb') hy ▸ hb'

theorem zf_hasPlay (h : M ⊨ zf) {s t : M} (hs : strategy s) (ht : strategy t)
    (n : M) (hn : nat n) : hasPlay s t n := by
  have hd : (Set.univ : Set M).Definable₁ L {i | hasPlay s t i} :=
    parameters (M := M) (n := 2) (k := 1)
      (dhasPlay (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![s,t]
  refine zf_induction h hd ?_ ?_ n hn
  · intro e he
    obtain ⟨w,hw⟩ := zf_omega h
    exact ⟨e,⟨w,hw,hw.1.mem_zero h he,
      fun i hi => (he i hi).elim,fun i hi => (he i hi).elim⟩,
      fun i hi => (he i hi).elim⟩
  · intro i j hi ih hij
    obtain ⟨z,hzi,hprev⟩ := ih
    obtain ⟨b,hb,_⟩ := turn.total h hs ht hi hzi
    obtain ⟨w,hw,hiw,gz⟩ := hzi
    obtain ⟨y,gy,hy,keep⟩ := gz.extend h hij ((hw.mem_iff _).mpr (turn.output hs ht hb))
    have eq {i' : M} (e : mem i' i) := graph.mono_agreement gz gy keep e
    refine ⟨y,⟨w,hw,hw.1.mem_succ h hiw hij,gy⟩,fun k hk => ?_⟩
    rcases (hij k).mp hk with hki | rfl
    · obtain ⟨p,v,hp,hv,hz⟩ := hprev k hki
      exact ⟨p,v,⟨hp.1,fun a ha u => (hp.2 a ha u).trans
        (eq (hi.transitive h _ _ hki ha) u)⟩,hv,keep k v hz⟩
    · exact ⟨z,b,⟨⟨w,hw,hiw,gz⟩,fun a ha u => eq ha u⟩,hb,hy⟩


theorem zf_compatible (h : M ⊨ zf) {s t : M} (hs : strategy s) (ht : strategy t)
    (i : M) (hi : nat i) : compatible s t i := by
  have hd : (Set.univ : Set M).Definable₁ L {k | before s t k} :=
    parameters (M := M) (n := 2) (k := 1)
      (dbefore (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![s,t]
  obtain ⟨j,hj⟩ := zf_succ h i
  have prev : before s t j := by
    refine zf_induction h hd ?_ ?_ j (hi.succ h hj)
    · exact fun e he k hk => (he k hk).elim
    intro a b ha ih hab k hk
    change before s t a at ih
    rcases (hab k).mp hk with earlier | same
    · exact ih k earlier
    subst k
    intro n m z y zn ym i₁ i₂ u
    obtain ⟨p,c,hp,hc,hzc⟩ := zn.2 a i₁
    obtain ⟨q,d,hq,hd',hyd⟩ := ym.2 a i₂
    obtain ⟨_,_,hn,gn⟩ := zn.1
    obtain ⟨_,_,hm,gm⟩ := ym.1
    have hn' : nat n := by obtain ⟨w,hw,hwn,_⟩ := zn.1; exact ⟨w,hw,hwn⟩
    have hm' : nat m := by obtain ⟨w,hw,hwm,_⟩ := ym.1; exact ⟨w,hw,hwm⟩
    obtain ⟨_,_,_,gp⟩ := hp.1
    obtain ⟨_,_,_,gq⟩ := hq.1
    have pq : p = q := by
      apply graph.ext h gp gq
      intro k v
      by_cases hka : mem k a
      · exact (hp.2 k hka v).trans ((ih k hka n m z y zn ym
          (hn'.transitive h _ _ i₁ hka) (hm'.transitive h _ _ i₂ hka) v).trans
          (hq.2 k hka v).symm)
      · exact ⟨fun h' => (hka (app_typed gp h').1).elim,fun h' => (hka (app_typed gq h').1).elim⟩
    subst q
    have hcd := (turn.total h hs ht ha hp.1).unique hc hd'
    subst d
    exact ⟨fun hz => app_unique gn hzc hz ▸ hyd, fun hy => app_unique gm hyd hy ▸ hzc⟩
  exact prev i hj.self

theorem zf_move_eq (h : M ⊨ zf) {s t n z i : M} (hs : strategy s)
    (ht : strategy t) (hz : played s t z n) (hi : mem i n) (b : M) :
    actualMove s t i b ↔ app z i b := by
  refine ⟨?_,fun hb => ⟨n,z,hz,hi,hb⟩⟩
  rintro ⟨m,y,hy,hm,hb⟩
  obtain ⟨w,hw,hn,_⟩ := hz.1
  exact (zf_compatible h hs ht i ((hw.mem_iff _).mp hn |>.mem_nat h _ hi)
    m n y z hy hz hm hi b).mp hb

theorem zf_actualMove (h : M ⊨ zf) {s t : M} (hs : strategy s)
    (ht : strategy t) (i : M) (hi : nat i) : ∃! b, actualMove s t i b := by
  obtain ⟨n,hn⟩ := zf_succ h i
  obtain ⟨z,hz⟩ := zf_hasPlay h hs ht n (hi.succ h hn)
  obtain ⟨_,_,_,g⟩ := hz.1
  exact (existsUnique_congr (zf_move_eq h hs ht hz hn.self)).mpr (g.2 i hn.self)


theorem zf_play_graph (h : M ⊨ zf) {s t : M} (hs : strategy s) (ht : strategy t) :
    ∃ z, baire z ∧ ∀ i b, app z i b ↔ actualMove s t i b := by
  obtain ⟨w,hw⟩ := zf_omega h
  obtain ⟨D,hD⟩ := zf_productBound h w w
  have hd : (Set.univ : Set M).Definable₁ L {p | playPair s t p} :=
    parameters (M := M) (n := 2) (k := 1)
      (dplayPair (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![s,t]
  obtain ⟨z,hz⟩ := zf_separation h D hd
  have ty : ∀ i b, actualMove s t i b → mem i w ∧ mem b w := by
    rintro i b ⟨n,y,hy,hi,hb⟩
    obtain ⟨w',hw',hn,g⟩ := hy.1
    have he := zf_omega_unique h hw hw'
    subst w'
    exact ⟨(hw.mem_iff _).mpr (((hw.mem_iff n).mp hn).mem_nat h _ hi),(app_typed g hb).2⟩
  have eq : ∀ i b, app z i b ↔ actualMove s t i b := by
    refine fun i b => ⟨?_,?_⟩
    · rintro ⟨p,hp,hpz⟩
      obtain ⟨j,c,hq,hc⟩ := ((hz p).mp hpz).2
      obtain ⟨rfl,rfl⟩ := orderedPair_inj hp hq
      exact hc
    · intro hb
      obtain ⟨p,hp⟩ := zf_orderedPair h i b
      obtain ⟨hi,hbw⟩ := ty i b hb
      exact ⟨p,hp,(hz p).mpr ⟨hD p i b hi hbw hp,i,b,hp,hb⟩⟩
  refine ⟨z,⟨w,hw,?_,?_⟩,eq⟩
  · intro p hp
    obtain ⟨i,b,hop,hb⟩ := ((hz p).mp hp).2
    exact ⟨i,b,(ty i b hb).1,(ty i b hb).2,hop⟩
  · intro i hi
    exact (existsUnique_congr (eq i)).mpr (zf_actualMove h hs ht i ((hw.mem_iff i).mp hi))

theorem zf_play (h : M ⊨ zf) {s t : M} (hs : strategy s) (ht : strategy t) :
    ∃ z, baire z ∧ followsI z s ∧ followsII z t := by
  obtain ⟨z,hz,eq⟩ := zf_play_graph h hs ht
  have atTurn (i : M) (hi : nat i) : ∃ p b, prefixOf z p i ∧ turn s t i p b ∧ app z i b := by
    obtain ⟨n,hn⟩ := zf_succ h i
    obtain ⟨y,hy⟩ := zf_hasPlay h hs ht n (hi.succ h hn)
    obtain ⟨p,b,hp,hb,hyb⟩ := hy.2 _ hn.self
    exact ⟨p,b,⟨hp.1,fun j hj u => (hp.2 j hj u).trans
      (((eq j u).trans (zf_move_eq h hs ht hy ((hn j).mpr (.inl hj)) u)).symm)⟩,hb,
      (eq i b).mpr ⟨n,y,hy,hn.self,hyb⟩⟩
  refine ⟨z,hz,?_,?_⟩
  · intro k hk
    obtain ⟨e,he⟩ := zf_add h hk hk
    obtain ⟨p,b,hp,⟨l,f,hf,hb⟩,hz'⟩ := atTurn e he.nat.2.2
    have eqk : l = k := (position_unique h he.nat.2.2).unique
      ⟨f,hf,hb.imp And.left And.left⟩ ⟨e,he,Or.inl rfl⟩
    subst l
    have eqf := zf_add_unique h hf he
    subst f
    rcases hb with hb | hb
    · exact ⟨e,p,b,he,hp,hb.2,hz'⟩
    · exact (zf_no_mem_self h e hb.1.self).elim
  · intro k hk
    obtain ⟨e,he⟩ := zf_add h hk hk
    obtain ⟨o,ho⟩ := zf_succ h e
    have hno := he.nat.2.2.succ h ho
    obtain ⟨p,b,hp,⟨l,f,hf,hb⟩,hz'⟩ := atTurn o hno
    have eqk : l = k := (position_unique h hno).unique
      ⟨f,hf,hb.imp And.left And.left⟩ ⟨e,he,Or.inr ho⟩
    subst l
    have eqf := zf_add_unique h hf he
    subst f
    rcases hb with hb | hb
    · exact (zf_no_mem_self h o (hb.1 ▸ ho.self)).elim
    · exact ⟨e,o,p,b,he,ho,hp,hb.2,hz'⟩

theorem sectionWinner_exclusive (h : M ⊨ zf) {A r s t : M}
    (hs : strategy s) (ht : strategy t) (hi : winsI A r s) (hii : winsII A r t) : False := by
  obtain ⟨z,hz,fi,fii⟩ := zf_play h hs ht
  exact hii z hz fii (hi z hz fi)

end IU822Internal
