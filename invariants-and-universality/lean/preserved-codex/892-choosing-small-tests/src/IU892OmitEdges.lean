import IU892RankBin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N)
universe u
variable {X : Type u} [L.Structure X] {w mu c k d a t : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

include hc hm in
theorem zero_cut_null (ck : Closed k c w) (atom : NoPointMass mu k c w)
    (h : LowerCut a mu k w (0 : N B).v (1 : N B).v) : NullBorel mu a c w := by
  apply null_of_budgets Z hw hm (closed_borel Z hw hc (h.closed Z hw hc hm ck))
  intro j jw _ o ho t
  obtain rfl := uniq_one Z hw ho
  apply h.upper Z hw hc hm ck atom
  let J : N B := ⟨j,jw⟩
  exact pos_le Z hw hm (IU823FO.next (0 : N B)) (l:=J)
    (k:=1) (by rw [time_zero]; exact IU823FO.zle _) t

def EdgeFree (d mu k w : X) :=
  ∀ i j a x, i ∈ₘ w → j ∈ₘ w → LowerCut a mu k w i j → x ∈ₘ d → x ∈ₘ a →
    ∃ y, y ∈ₘ a ∧ Before w x y

include hc hm in
theorem edge_bank (ck : Closed k c w) (atom : NoPointMass mu k c w)
    (a0 : LowerCut a mu k w (0 : N B).v (1 : N B).v) :
    ∃ F, Graph F w ∧ (∀ n t, Get F n t → Closed t c w ∧ NullBorel mu t c w ∧ Sub a t) ∧
      ∀ i j v, i ∈ₘ w → j ∈ₘ w → LowerCut v mu k w i j →
        ∃ n t, Get F n t ∧ ∀ x, x ∈ₘ v → (∀ y, y ∈ₘ v → ¬ Before w x y) → x ∈ₘ t := by
  let z := (0 : N B).v
  have hz : EmptySet z := zero_empty Z hw
  have ca := a0.closed Z hw hc hm ck
  have na := zero_cut_null Z hw hc hm ck atom a0
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨dom,R,pd,fr,onto⟩ := Pairing.pairs Z hw
  let Spec (n t : X) := ∃ b i j u l, Get R n b ∧ OP b i j ∧
      LowerCut u mu k w i j ∧ Last w u z l ∧ JoinSet t a l
  have unique {n t t' : X} (h : Spec n t) (g : Spec n t') : t = t' := by
    obtain ⟨b,i,j,u,l,e,r,q,m,s⟩ := h
    obtain ⟨b',i',j',u',l',e',r',q',m',s'⟩ := g
    obtain rfl := fr.single e' e
    obtain ⟨rfl,rfl⟩ := r.inj r'
    obtain rfl := Z.ext fun x => (q x).trans (q' x).symm
    obtain rfl := Z.ext fun x => (m x).trans (m' x).symm
    exact Z.ext fun x => (s x).trans (s' x).symm
  have make (n : X) (nw : n ∈ₘ w) : ∃ t, Spec n t ∧ Closed t c w ∧ NullBorel mu t c w ∧ Sub a t := by
    obtain ⟨b,e⟩ := fr.total nw
    obtain ⟨i,j,_,_,r⟩ := (pd b).mp (fr.range e)
    obtain ⟨u,q⟩ := lower_exists Z mu k w i j
    obtain ⟨l,cl,nl,m⟩ := last_null Z hw hc hm ck atom (r:=u) (fun _ h => ((q _).mp h).1) z
    obtain ⟨t,s⟩ := Z.join a l
    exact ⟨t,⟨b,i,j,u,l,e,r,q,m,s⟩,ca.join Z hw hc cl s,null_join Z hw hm na nl s,
      fun x h => (s x).mpr (.inl h)⟩
  obtain ⟨F,hF,ev⟩ := Z.makeMap w p (fun v => ∃ b i j u l, Get (v (par R)) (v fstV) b ∧
    OP b i j ∧ LowerCut u (v (par mu)) (v (par k)) (v (par w)) i j ∧
    Last (v (par w)) u (v (par z)) l ∧ JoinSet (v sndV) (v (par a)) l)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.ex
        apply D.conj; apply D.Get; apply D.conj; apply D.OP; apply D.conj
        apply lowerCutD; apply D.conj; apply lastD; apply D.JoinSet)
    (by intro n nw
        obtain ⟨t,g,ct,_⟩ := make n nw
        exact ⟨t,⟨(hp _).mpr ct.1,g⟩,fun _ h => unique h.2 g⟩)
  change ∀ n t, Get F n t → Spec n t at ev
  refine ⟨F,hF.1,fun n t e => ?_,fun i j v iw jw q => ?_⟩
  · obtain ⟨s,g,h⟩ := make n (hF.1.domain e)
    exact unique g (ev _ _ e) ▸ h
  obtain ⟨b,op⟩ := Z.op i j
  obtain ⟨n,e⟩ := onto b (pd.get iw jw op)
  obtain ⟨t,h⟩ := hF.total (fr.1.domain e)
  obtain ⟨b',i',j',u,l,e',r,m,hl,ht⟩ := ev _ _ h
  obtain rfl := fr.single e' e
  obtain ⟨rfl,rfl⟩ := op.inj r
  obtain rfl := Z.ext fun x => (m x).trans (q x).symm
  exact ⟨n,t,h,fun x xv last => (ht x).mpr (.inr ((hl x).mpr ⟨xv,fun y t => (hz y t).elim,
    fun y yv _ => last y yv⟩))⟩

#print axioms edge_bank
end IU892Transfer
