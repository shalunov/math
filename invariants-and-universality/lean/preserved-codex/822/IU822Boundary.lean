import IU822Blocks

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb OpenRead CodeChoice
universe u
variable {M : Type u} [L.Structure M]

/-- A possible pair of moves above p. The first move carries v, then
the strategy s responds, and the resulting prefix has length n. -/
def reply (s p v a r n : M) : Prop :=
  ∃ z i j q b u l t c, baire z ∧ prefixOf z p i ∧ succ i j ∧
    app z i a ∧ blockLegal z i ∧ blockAt z i u l v ∧
    prefixOf z q j ∧ app s q b ∧ app z j b ∧
    blockLegal z j ∧ blockAt z j t n c ∧ prefixOf r t n

def admitsReply (s p v r : M) : Prop := ∃ a n, reply s p v a r n

def indexedReply (s k r : M) : Prop :=
  ∃ p m v, enc p m ∧ pairCode m v k ∧ admitsReply s p v r

def offBoundary (s k r : M) : Prop :=
  binary r ∧ (indexedReply s k r ∨ ∃ n, nat n ∧
    ∀ x, binary x → agrees x r n → ¬indexedReply s k x)

def offGraph (s k D : M) : Prop := ∀ r, mem r D ↔ offBoundary s k r

def offEntry (s k p : M) : Prop := ∃ D, orderedPair p k D ∧ offGraph s k D

def regularInput (s r : M) : Prop := binary r ∧ ∀ k, nat k → offBoundary s k r

def regSet (s D : M) : Prop := ∀ r, mem r D ↔ regularInput s r

def failsAt (s k D : M) : Prop := ∀ r, mem r D ↔ binary r ∧ ¬ offBoundary s k r

def failureEntry (s k p : M) : Prop := ∃ D, orderedPair p k D ∧ failsAt s k D

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb OpenRead CodeChoice

theorem dreply (s p v a r n : α) :
    Expressible (M := M) (fun valuation => reply (valuation s) (valuation p) (valuation v) (valuation a) (valuation r) (valuation n)) :=
  dex (dex (dex (dex (dex (dex (dex (dex (dex (dand (dbaire (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))))) (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl p))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl a)))))))))) (dand (dblockLegal (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (dand (dblockAt (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl v)))))))))) (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl s))))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dblockLegal (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (dand (dblockAt (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl n))))))))) (.inr ())) (dprefixOf (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl r))))))))) (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl n)))))))))))))))))))))))))))))

theorem dadmitsReply (s p v r : α) :
    Expressible (M := M) (fun valuation => admitsReply (valuation s) (valuation p) (valuation v) (valuation r)) :=
  dex (dex (dreply (.inl (.inl s)) (.inl (.inl p)) (.inl (.inl v)) (.inl (.inr ())) (.inl (.inl r)) (.inr ())))

theorem dindexedReply (s k r : α) :
    Expressible (M := M) (fun valuation => indexedReply (valuation s) (valuation k) (valuation r)) :=
  dex (dex (dex (dand (denc (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl k)))) (dadmitsReply (.inl (.inl (.inl s))) (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inl (.inl r))))))))

theorem doffBoundary (s k r : α) :
    Expressible (M := M) (fun valuation => offBoundary (valuation s) (valuation k) (valuation r)) :=
  dand (dbinary r) (dor (dindexedReply s k r) (dex (dand (dnat (.inr ())) (dall (dimp (dbinary (.inr ())) (dimp (dagrees (.inr ()) (.inl (.inl r)) (.inl (.inr ()))) (dnot (dindexedReply (.inl (.inl s)) (.inl (.inl k)) (.inr ())))))))))

theorem doffGraph (s k D : α) :
    Expressible (M := M) (fun valuation => offGraph (valuation s) (valuation k) (valuation D)) :=
  dall (diff (dmem (.inr ()) (.inl D)) (doffBoundary (.inl s) (.inl k) (.inr ())))

theorem doffEntry (s k p : α) :
    Expressible (M := M) (fun valuation => offEntry (valuation s) (valuation k) (valuation p)) :=
  dex (dand (dorderedPair (.inl p) (.inl k) (.inr ())) (doffGraph (.inl s) (.inl k) (.inr ())))

theorem dregularInput (s r : α) :
    Expressible (M := M) (fun valuation => regularInput (valuation s) (valuation r)) :=
  dand (dbinary r) (dall (dimp (dnat (.inr ())) (doffBoundary (.inl s) (.inr ()) (.inl r))))

theorem dregSet (s D : α) :
    Expressible (M := M) (fun valuation => regSet (valuation s) (valuation D)) :=
  dall (diff (dmem (.inr ()) (.inl D)) (dregularInput (.inl s) (.inr ())))

theorem dfailsAt (s k D : α) :
    Expressible (M := M) (fun valuation => failsAt (valuation s) (valuation k) (valuation D)) :=
  dall (diff (dmem (.inr ()) (.inl D)) (dand (dbinary (.inr ())) (dnot (doffBoundary (.inl s) (.inl k) (.inr ())))))

theorem dfailureEntry (s k p : α) :
    Expressible (M := M) (fun valuation => failureEntry (valuation s) (valuation k) (valuation p)) :=
  dex (dand (dorderedPair (.inl p) (.inl k) (.inr ())) (dfailsAt (.inl s) (.inl k) (.inr ())))

end IU822Internal.Code

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code OpenRead CodeChoice
universe u
variable {M : Type u} [L.Structure M]


theorem reply.length {s p v a r n : M} (hr : reply s p v a r n) : nat n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := hr
  exact ht.1.length

theorem reply.locality {s p v a r n x : M} (hr : reply s p v a r n)
    (he : agrees x r n) : reply s p v a x n := by
  obtain ⟨z,i,j,q,b,u,l,t,c,hz,hp,hj,ha,hi,hu,hq,hs,hb,hl,ht,hpr⟩ := hr
  exact ⟨z,i,j,q,b,u,l,t,c,hz,hp,hj,ha,hi,hu,hq,hs,hb,hl,ht,hpr.1,
    fun i hi b => (hpr.2 i hi b).trans (he i hi b).symm⟩

theorem indexedReply.locality {s k r : M} (hr : indexedReply s k r) :
    ∃ n, nat n ∧ ∀ x, agrees x r n → indexedReply s k x := by
  obtain ⟨p,m,v,he,hv,a,n,hrep⟩ := hr
  exact ⟨n,hrep.length,fun x hx => ⟨p,m,v,he,hv,a,n,hrep.locality hx⟩⟩

theorem offBoundary.locality {s k r : M} (hr : offBoundary s k r) :
    ∃ n, nat n ∧ ∀ x, binary x → agrees x r n → offBoundary s k x := by
  rcases hr.2 with h | ⟨n,hn,hu⟩
  · obtain ⟨n,hn,hall⟩ := h.locality
    exact ⟨n,hn,fun x hx he => ⟨hx,.inl (hall x he)⟩⟩
  · exact ⟨n,hn,fun x hx he => ⟨hx,.inr ⟨n,hn,
      fun y hy hey => hu y hy (agrees_trans hey he)⟩⟩⟩

theorem offGraph.dense (h : M ⊨ zf) {s k D : M} (hd : offGraph s k D) :
    denseOpen D := by
  constructor
  · refine ⟨fun r hr => ((hd r).mp hr).1,fun r hr => ?_⟩
    obtain ⟨n,hn,hall⟩ := ((hd r).mp hr).locality
    exact ⟨n,hn,fun x hx he => (hd x).mpr (hall x hx he)⟩
  · intro r n hr hn
    by_cases hh : ∃ x, binary x ∧ agrees x r n ∧ indexedReply s k x
    · obtain ⟨x,hx,he,hxk⟩ := hh
      obtain ⟨m,hm,hall⟩ := hxk.locality
      rcases compare_nat h hn hm with hmn | hmn | hmn
      · exact ⟨x,n,hx,hn,.inl rfl,he,fun y hy hay => (hd y).mpr ⟨hy,.inl
          (hall y (agrees_shorten hay (fun _ => hn.transitive h _ _ hmn)))⟩⟩
      · exact ⟨x,m,hx,hm,.inl hmn,he,fun y hy hay => (hd y).mpr ⟨hy,.inl (hall y hay)⟩⟩
      · exact ⟨x,m,hx,hm,.inr hmn,he,fun y hy hay => (hd y).mpr ⟨hy,.inl (hall y hay)⟩⟩
    · exact ⟨r,n,hr,hn,.inl rfl,agrees_refl _ _,fun y hy hay => (hd y).mpr
        ⟨hy,.inr ⟨n,hn,fun x hx hxy hi => hh ⟨x,hx,agrees_trans hxy hay,hi⟩⟩⟩⟩


theorem zf_off (h : M ⊨ zf) (s k : M) : ∃! D, offGraph s k D := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | offBoundary s k r} :=
    parameters (M := M) (n := 2) (k := 1) (doffBoundary (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![s,k]
  obtain ⟨D,hD⟩ := zf_separation h B hd
  have h₁ : offGraph s k D := fun r => (hD r).trans ⟨And.right,fun p => ⟨(hB r).mpr p.1,p⟩⟩
  exact ⟨D,h₁,fun E hE => zf_extensionality h E D fun r => (hE r).trans (h₁ r).symm⟩

theorem zf_offSeq (h : M ⊨ zf) (s : M) :
    ∃ F Y, sequenceIn F Y ∧ ∀ k U, nat k → (app F k U ↔ offGraph s k U) := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  obtain ⟨Y,hY⟩ := zf_power h B
  obtain ⟨W,hW⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₂ L {p | offEntry s p.1 p.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (doffEntry (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![s]
  obtain ⟨F,g,e⟩ := replaceGraph h W Y (offGraph s) hd (fun k _ => zf_off h s k)
    (fun _ U _ hu => (hY U).mpr (fun r hr => (hB r).mpr (((hu r).mp hr).1)))
  exact ⟨F,Y,⟨W,hW,g⟩,fun k U hk => e k U ((hW.mem_iff k).mpr hk)⟩

theorem zf_fail (h : M ⊨ zf) (s k : M) : ∃! D, failsAt s k D := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | ¬offBoundary s k r} :=
    parameters (M := M) (n := 2) (k := 1) (dnot (doffBoundary (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0))) ![s,k]
  obtain ⟨D,hD⟩ := zf_separation h B hd
  have h₁ : failsAt s k D := fun r => (hD r).trans (and_congr (hB r) Iff.rfl)
  exact ⟨D,h₁,fun E hE => zf_extensionality h E D fun r => (hE r).trans (h₁ r).symm⟩

theorem zf_failSeq (h : M ⊨ zf) (s : M) :
    ∃ F Y, sequenceIn F Y ∧ ∀ k U, nat k → (app F k U ↔ failsAt s k U) := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  obtain ⟨Y,hY⟩ := zf_power h B
  obtain ⟨W,hW⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₂ L {p | failureEntry s p.1 p.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (dfailureEntry (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![s]
  obtain ⟨F,g,e⟩ := replaceGraph h W Y (failsAt s) hd (fun k _ => zf_fail h s k)
    (fun _ U _ hu => (hY U).mpr (fun r hr => (hB r).mpr (((hu r).mp hr).1)))
  exact ⟨F,Y,⟨W,hW,g⟩,fun k U hk => e k U ((hW.mem_iff k).mpr hk)⟩


theorem zf_regular_domain (h : M ⊨ zf) (s : M) :
    ∃ D, regSet s D ∧ comeager D := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | regularInput s r} :=
    parameters (M := M) (n := 1) (k := 1)
      (dregularInput (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![s]
  obtain ⟨D,hD⟩ := zf_separation h B hd
  have h₁ : regSet s D := fun r => (hD r).trans ⟨And.right,fun p => ⟨(hB r).mpr p.1,p⟩⟩
  obtain ⟨F,Y,hF,hf⟩ := zf_failSeq h s
  refine ⟨D,h₁,comeager_of_dense_open (fun r hr => ((h₁ r).mp hr).1) hF ?_ ?_⟩
  · intro k U hk hu
    obtain ⟨V,hV,_⟩ := zf_off h s k
    exact ⟨V,hV.dense h,fun r => (((hf k U hk).mp hu) r).trans
      (and_congr Iff.rfl (not_congr (hV r).symm))⟩
  · intro r hr avoid
    refine (h₁ r).mpr ⟨hr,fun k hk => ?_⟩
    obtain ⟨U,hU,_⟩ := zf_fail h s k
    by_contra hn
    exact avoid k U hk ((hf k U hk).mpr hU) ((hU r).mpr ⟨hr,hn⟩)

theorem regularInput.success (h : M ⊨ zf) {s r p i v : M}
    (hr : regularInput s r) (hp : history p i) (hv : nat v)
    (dense : ∀ n, nat n → ∃ x, binary x ∧ agrees x r n ∧ admitsReply s p v x) :
    admitsReply s p v r := by
  obtain ⟨m,hm,_⟩ := enc_total h hp
  obtain ⟨k,hk⟩ := pairCode_total h hm.nat hv
  rcases (hr.2 k hk.2.2.1).2 with hhit | ⟨n,hn,hnone⟩
  · obtain ⟨q,m',v',hq,hk',hs⟩ := hhit
    obtain ⟨rfl,rfl⟩ := hk.inj h hk'
    exact hq.inj h hm ▸ hs
  · obtain ⟨x,hx,he,hw⟩ := dense n hn
    exact (hnone x hx he ⟨p,m,v,hm,hk,hw⟩).elim

end IU822Internal
