import IU822EnvelopeChoice
import IU822Solovay

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb CodeChoice MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]

def represented (s k r : M) : Prop :=
  ∃ z w i p, baire z ∧ followsI z s ∧ writesPair z r w ∧ prefixOf z p i ∧ enc p k

def inputsAt (s k X : M) : Prop :=
  ∀ r, mem r X ↔ represented s k r

def atEntry (s k q : M) : Prop :=
  ∃ X, orderedPair q k X ∧ inputsAt s k X

def moveFits (s G p a r : M) : Prop :=
  ∃ z x w i j q l V, baire z ∧ followsI z s ∧ writesPair z x w ∧ prefixOf z p i ∧
    app z i a ∧ succ i j ∧ prefixOf z q j ∧ enc q l ∧ app G l V ∧ mem r V ∧ agrees x r j

def possibleAt (s G k r : M) : Prop :=
  ∃ p a, enc p k ∧ moveFits s G p a r

def enveloped (s G : M) : Prop :=
  ∀ k U, nat k → app G k U → openCantor U ∧ ∀ r, represented s k r → mem r U

def branching (s G k V : M) : Prop :=
  ∀ r, mem r V ↔ possibleAt s G k r

def liveAt (G p r : M) : Prop :=
  ∃ k U, enc p k ∧ app G k U ∧ mem r U

def survives (s G r : M) : Prop :=
  binary r ∧ (∀ p i, history p i → zero i → liveAt G p r) ∧
    ∀ p, liveAt G p r → ∃ a, moveFits s G p a r

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb CodeChoice MeasureLimits OpenRead

theorem drepresented (s k r : α) :
    Expressible (M := M) (fun valuation => represented (valuation s) (valuation k) (valuation r)) :=
  dex (dex (dex (dex (dand (dbaire (.inl (.inl (.inl (.inr ()))))) (dand (dfollowsI (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl s))))) (dand (dwritesPair (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl r)))) (.inl (.inl (.inr ())))) (dand (dprefixOf (.inl (.inl (.inl (.inr ())))) (.inr ()) (.inl (.inr ()))) (denc (.inr ()) (.inl (.inl (.inl (.inl k))))))))))))

theorem dinputsAt (s k X : α) :
    Expressible (M := M) (fun valuation => inputsAt (valuation s) (valuation k) (valuation X)) :=
  dall (diff (dmem (.inr ()) (.inl X)) (drepresented (.inl s) (.inl k) (.inr ())))

theorem datEntry (s k q : α) :
    Expressible (M := M) (fun valuation => atEntry (valuation s) (valuation k) (valuation q)) :=
  dex (dand (dorderedPair (.inl q) (.inl k) (.inr ())) (dinputsAt (.inl s) (.inl k) (.inr ())))

theorem dmoveFits (s G p a r : α) :
    Expressible (M := M) (fun valuation => moveFits (valuation s) (valuation G) (valuation p) (valuation a) (valuation r)) :=
  dex (dex (dex (dex (dex (dex (dex (dex (dand (dbaire (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))) (dand (dfollowsI (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl s))))))))) (dand (dwritesPair (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl p)))))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl a))))))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (dand (denc (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl G)))))))) (.inl (.inr ())) (.inr ())) (dand (dmem (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl r)))))))) (.inr ())) (dagrees (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl r)))))))) (.inl (.inl (.inl (.inr ()))))))))))))))))))))))

theorem dpossibleAt (s G k r : α) :
    Expressible (M := M) (fun valuation => possibleAt (valuation s) (valuation G) (valuation k) (valuation r)) :=
  dex (dex (dand (denc (.inl (.inr ())) (.inl (.inl k))) (dmoveFits (.inl (.inl s)) (.inl (.inl G)) (.inl (.inr ())) (.inr ()) (.inl (.inl r)))))

theorem denveloped (s G : α) :
    Expressible (M := M) (fun valuation => enveloped (valuation s) (valuation G)) :=
  dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dapp (.inl (.inl G)) (.inl (.inr ())) (.inr ())) (dand (dopenCantor (.inr ())) (dall (dimp (drepresented (.inl (.inl (.inl s))) (.inl (.inl (.inr ()))) (.inr ())) (dmem (.inr ()) (.inl (.inr ())))))))))

theorem dbranching (s G k V : α) :
    Expressible (M := M) (fun valuation => branching (valuation s) (valuation G) (valuation k) (valuation V)) :=
  dall (diff (dmem (.inr ()) (.inl V)) (dpossibleAt (.inl s) (.inl G) (.inl k) (.inr ())))

theorem dliveAt (G p r : α) :
    Expressible (M := M) (fun valuation => liveAt (valuation G) (valuation p) (valuation r)) :=
  dex (dex (dand (denc (.inl (.inl p)) (.inl (.inr ()))) (dand (dapp (.inl (.inl G)) (.inl (.inr ())) (.inr ())) (dmem (.inl (.inl r)) (.inr ())))))

theorem dsurvives (s G r : α) :
    Expressible (M := M) (fun valuation => survives (valuation s) (valuation G) (valuation r)) :=
  dand (dbinary r) (dand (dall (dall (dimp (dhistory (.inl (.inr ())) (.inr ())) (dimp (dzero (.inr ())) (dliveAt (.inl (.inl G)) (.inl (.inr ())) (.inl (.inl r))))))) (dall (dimp (dliveAt (.inl G) (.inr ()) (.inl r)) (dex (dmoveFits (.inl (.inl s)) (.inl (.inl G)) (.inl (.inr ())) (.inr ()) (.inl (.inl r)))))))

end IU822Internal.Code

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code CodeChoice MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]

theorem represented.binary {s k r : M} (hr : represented s k r) : binary r := by
  obtain ⟨_,_,_,_,_,_,hw,_⟩ := hr
  exact hw.1

theorem zf_represented (h : M ⊨ zf) (s : M) :
    ∃ F D, sequenceIn F D ∧ ∀ k X, nat k → app F k X → inputsAt s k X := by
  obtain ⟨C,hC⟩ := zf_binaryCarrier h
  obtain ⟨D,hD⟩ := zf_power h C
  obtain ⟨W,hW⟩ := zf_omega h
  have ht : ∀ k, mem k W → ∃! X, inputsAt s k X := by
    intro k _
    have hd : (Set.univ : Set M).Definable₁ L {r | represented s k r} :=
      parameters (M := M) (n := 2) (k := 1)
        (drepresented (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![s,k]
    obtain ⟨X,hX⟩ := zf_separation h C hd
    have he : inputsAt s k X := fun r =>
      (hX r).trans ⟨And.right,fun hr => ⟨(hC r).mpr hr.binary,hr⟩⟩
    exact ⟨X,he,fun Y hy => zf_extensionality h Y X (fun r => (hy r).trans (he r).symm)⟩
  have hd : (Set.univ : Set M).Definable₂ L {q | atEntry s q.1 q.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (datEntry (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![s]
  obtain ⟨F,gF,eF⟩ := replaceGraph h W D (inputsAt s) hd ht
    (fun _ X _ hx => (hD X).mpr (fun r hr => (hC r).mpr ((hx r).mp hr).binary))
  exact ⟨F,D,⟨W,hW,gF⟩,fun k X hk => (eF k X ((hW.mem_iff k).mpr hk)).mp⟩

theorem moveFits.localAt (h : M ⊨ zf) {s G p a r : M}
    (hg : enveloped s G) (hf : moveFits s G p a r) :
    binary r ∧ nat a ∧ ∃ n, nat n ∧ ∀ x, binary x → agrees x r n → moveFits s G p a x := by
  obtain ⟨z,x,w,i,j,q,l,V,hz,hs,hw,hp,ha,hij,hq,hl,hV,hr,hxr⟩ := hf
  have hv := (hg l V hl.nat hV).1
  obtain ⟨m,hm,hinside⟩ := hv.2 r hr
  obtain ⟨W,hW,hj,_⟩ := hq.1
  obtain ⟨n,hn,hmn,hjn⟩ := DenseChoice.above h hm ((hW.mem_iff j).mp hj)
  have hna : nat a := by
    obtain ⟨D,hD,g⟩ := hz
    exact ⟨D,hD,(app_typed g ha).2⟩
  refine ⟨hv.1 r hr,hna,n,hn,fun y hy he => ⟨z,x,w,i,j,q,l,V,hz,hs,hw,hp,ha,hij,hq,hl,hV,?_,?_⟩⟩
  · exact hinside y hy (agrees_shorten he (fun k hk => hn.transitive h m k hmn hk))
  · exact agrees_trans hxr (agrees_symm (agrees_shorten he
      (fun k hk => hn.transitive h j k hjn hk)))

theorem zf_branching (h : M ⊨ zf) {s G D : M}
    (hf : sequenceIn G D) (hg : enveloped s G) (k : M) :
    ∃ V, branching s G k V ∧ openCantor V ∧ ∀ r, represented s k r → mem r V := by
  obtain ⟨C,hC⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | possibleAt s G k r} :=
    parameters (M := M) (n := 3) (k := 1)
      (dpossibleAt (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![s,G,k]
  obtain ⟨V,hV⟩ := zf_separation h C hd
  have he : branching s G k V := by
    refine fun r => (hV r).trans ⟨And.right,fun hr => ⟨?_,hr⟩⟩
    obtain ⟨_,_,_,hm⟩ := hr
    exact (hC r).mpr (hm.localAt h hg).1
  refine ⟨V,he,⟨fun r hr => (hC r).mp ((hV r).mp hr).1,?_⟩,?_⟩
  · intro r hr
    obtain ⟨p,a,hp,hm⟩ := (he r).mp hr
    obtain ⟨n,hn,hl⟩ := (hm.localAt h hg).2.2
    exact ⟨n,hn,fun x hx ha => (he x).mpr ⟨p,a,hp,hl x hx ha⟩⟩
  · rintro r ⟨z,w,i,p,hz,hs,hw,hp,hk⟩
    obtain ⟨_,hW,hi,_⟩ := hp.1
    have hni := (hW.mem_iff i).mp hi
    obtain ⟨j,hj⟩ := zf_succ h i
    obtain ⟨q,hq,_⟩ := zf_playPrefix h hz (hni.succ h hj)
    obtain ⟨l,hl,_⟩ := enc_total h hq.1
    obtain ⟨U,hU⟩ := read hf hl.nat
    have hru := (hg l U hl.nat hU).2 r ⟨z,w,j,q,hz,hs,hw,hq,hl⟩
    have ha : ∃ a, app z i a := by
      obtain ⟨_,h',gz⟩ := hz
      exact (gz.2 i ((h'.mem_iff i).mpr hni)).exists
    obtain ⟨a,hza⟩ := ha
    exact (he r).mpr ⟨p,a,hk,z,r,w,i,j,q,l,U,hz,hs,hw,hp,hza,hj,hq,hl,hU,hru,agrees_refl r j⟩

end IU822Internal
