import IU822Reply
import IU822Piece

/-! Stability of the selected plays gives one internal continuous graph of
winning outputs on the piece. Bit k depends only on plays through the odd
move at 2k+1. Internal replacement then supplies the graph used by zf_piece. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb
universe u
variable {M : Type u} [L.Structure M]

def selectedPlay (s r w z : M) : Prop :=
  baire z ∧ followsII z s ∧ ∃ t, strategy t ∧
    (∀ p i a, history p i → (app t p a ↔ pick s r w p a)) ∧ followsI z t

def stableAt (s r w z i : M) : Prop :=
  ∃ n, nat n ∧ ∀ x y, agrees x r n → selectedPlay s x w y → agrees z y i

def selectionOutput (s w r v : M) : Prop := ∃ z, selectedPlay s r w z ∧ writes z r v

def selectionPair (s w r q : M) : Prop := ∃ v, orderedPair q r v ∧ selectionOutput s w r v

namespace Code

theorem dselectedPlay {α : Type} (s r w z : α) :
    Expressible (M := M) (fun valuation => selectedPlay (valuation s) (valuation r) (valuation w) (valuation z)) :=
  dand (dbaire z) (dand (dfollowsII z s) (dex (dand (dstrategy (.inr ())) (dand (dall (dall (dall (dimp (dhistory (.inl (.inl (.inr ()))) (.inl (.inr ()))) (diff (dapp (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inr ())) (dpick (.inl (.inl (.inl (.inl s)))) (.inl (.inl (.inl (.inl r)))) (.inl (.inl (.inl (.inl w)))) (.inl (.inl (.inr ()))) (.inr ()))))))) (dfollowsI (.inl z) (.inr ()))))))

theorem dstableAt {α : Type} (s r w z i : α) :
    Expressible (M := M) (fun valuation => stableAt (valuation s) (valuation r) (valuation w) (valuation z) (valuation i)) :=
  dex (dand (dnat (.inr ())) (dall (dall (dimp (dagrees (.inl (.inr ())) (.inl (.inl (.inl r))) (.inl (.inl (.inr ())))) (dimp (dselectedPlay (.inl (.inl (.inl s))) (.inl (.inr ())) (.inl (.inl (.inl w))) (.inr ())) (dagrees (.inl (.inl (.inl z))) (.inr ()) (.inl (.inl (.inl i)))))))))

theorem dselectionOutput {α : Type} (s w r v : α) :
    Expressible (M := M) (fun valuation => selectionOutput (valuation s) (valuation w) (valuation r) (valuation v)) :=
  dex (dand (dselectedPlay (.inl s) (.inl r) (.inl w) (.inr ())) (dwrites (.inr ()) (.inl r) (.inl v)))

theorem dselectionPair {α : Type} (s w r q : α) :
    Expressible (M := M) (fun valuation => selectionPair (valuation s) (valuation w) (valuation r) (valuation q)) :=
  dex (dand (dorderedPair (.inl q) (.inl r) (.inr ())) (dselectionOutput (.inl s) (.inl w) (.inl r) (.inr ())))

end Code

theorem selectedPlay.exists (h : M ⊨ zf) {s w : M} (hs : strategy s) (hw : binary w)
    (r : M) : ∃ z, selectedPlay s r w z := by
  obtain ⟨t,ht,et⟩ := zf_pick h (s := s) (r := r) hw
  obtain ⟨z,hz,hI,hII⟩ := zf_play h ht hs
  exact ⟨z,hz,hII,t,ht,et,hI⟩

/-- A neighborhood of r on which the kth output bit is fixed. -/
theorem writes.stable (h : M ⊨ zf) {s r w z v : M} (hv : writes z r v)
    (hstab : ∀ i, nat i → stableAt s r w z i) (k : M) (hk : nat k) :
    ∃ n, nat n ∧ ∀ x u, agrees x r n → selectionOutput s w x u →
      ∀ b, app v k b ↔ app u k b := by
  obtain ⟨e,i,p,l,b,he,hi,hp,hb⟩ := hv.2.2.2 k hk
  obtain ⟨j,hj⟩ := zf_succ h i
  obtain ⟨n,hn,hloc⟩ := hstab j ((he.nat.2.2.succ h hi).succ h hj)
  refine ⟨n,hn,?_⟩
  rintro x u hx ⟨y,hy,hu⟩ a
  have hzy := hloc x y hx hy
  have hpy : blockAt y i p l b := by
    obtain ⟨c,d,hc,hd,hzd⟩ := hp.2.2.2
    exact ⟨hp.1,hp.2.1,hp.2.2.1,c,d,hc,hd,(hzy i hj.self d).mp hzd⟩
  obtain ⟨f,t,q,m,c,hf,ht,hq,hc⟩ := hu.2.2.2 k hk
  have ee := zf_add_unique h he hf
  subst f
  have ei := zf_succ_unique h hi ht
  subst t
  obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hy.1 hpy hq
  exact CodeChoice.eq_move (hv.2.1.baire h) (hu.2.1.baire h) hb hc a

theorem zf_selection (h : M ⊨ zf) {s w A D : M} (hs : strategy s) (hw : binary w)
    (hD : cantorSubset D)
    (hout : ∀ r z, mem r D → selectedPlay s r w z →
      (∃ v, writes z r v ∧ winningCode A r v) ∧ ∀ i, nat i → stableAt s r w z i) :
    ∃ c, binary c ∧ ∀ r, mem r D → lookupDomain A c r := by
  obtain ⟨B,hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₂ L {q | selectionPair s w q.1 q.2} :=
    parameters (M := M) (n := 2) (k := 2)
      (dselectionPair (α := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0) (.inr 1)) ![s,w]
  have ht : ∀ r, mem r D → ∃! v, selectionOutput s w r v := by
    intro r hr
    obtain ⟨z,hz⟩ := selectedPlay.exists h hs hw r
    obtain ⟨⟨v,hv,_⟩,hstab⟩ := hout r z hr hz
    refine ⟨v,⟨z,hz,hv⟩,?_⟩
    rintro u ⟨y,hy,hu⟩
    apply SplitProof.binary_ext h hu.2.1 hv.2.1
    intro k hk a
    obtain ⟨n,_,hloc⟩ := hv.stable h hstab k hk
    exact (hloc r u (agrees_refl r n) ⟨y,hy,hu⟩ a).symm
  obtain ⟨R,gR,eR⟩ := CodeChoice.replaceGraph h D B (selectionOutput s w) hd ht (by
    rintro _ v _ ⟨_,_,hv⟩
    exact (hB v).mpr hv.2.1)
  refine zf_piece h hD gR ?_ ?_
  · intro r v hr hrv
    obtain ⟨z,hz,hv⟩ := (eR r v hr).mp hrv
    obtain ⟨u,hu,hwin⟩ := (hout r z hr hz).1
    have he := (hu.unique h hz.1 hv).2
    exact he ▸ hwin
  · intro r v hr hrv k hk
    obtain ⟨z,hz,hv⟩ := (eR r v hr).mp hrv
    obtain ⟨n,hn,hloc⟩ := hv.stable h (hout r z hr hz).2 k hk
    exact ⟨n,hn,fun x u hx he hxu => hloc x u he ((eR x u hx).mp hxu)⟩

end IU822Internal
