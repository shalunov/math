import IU892DBaireCatStep

/-! Iterate the least-code transition in the model. The first component
of each state tracks the stage, so internal induction suffices even for
nonstandard omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.BaireCat
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c W F A s t R d f i j k n a b x y z p q : M}

def At (W R i t : M) : Prop := ∃ p j, Get R i p ∧ OP p i j ∧ Get W j t

theorem atD (W R i t : α) :
    D fun e : α → M => At (e W) (e R) (e i) (e t) := by
  unfold At
  apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj; apply D.OP; apply D.Get

theorem At.unique (hW : Graph W w) (hR : Graph R w)
    (hs : At W R i s) (ht : At W R i t) : s = t := by
  obtain ⟨p,j,hp,hpj,hs⟩ := hs
  obtain ⟨q,k,hq,hqk,ht⟩ := ht
  have e := hR.2.2 _ _ _ hq hp
  subst q
  have e' := (hqk.inj hpj).2
  subst k
  exact hW.2.2 _ _ _ hs ht

theorem At.domain (hR : Graph R w) (h : At W R i t) : i ∈ₘ w := by
  obtain ⟨_,_,hi,_⟩ := h
  exact hR.domain hi

theorem At.word (hWr : ∀ s, (∃ i, Get W i s) ↔ Word s w) (h : At W R i t) :
    Word t w := by
  obtain ⟨_,j,_,_,ht⟩ := h
  exact (hWr t).mp ⟨j,ht⟩

def Advances (W R F : M) : Prop :=
  ∀ i j t, At W R i t → Succ j i →
    ∃ u, At W R j u ∧ Sub t u ∧ (∃ a, Get u i a) ∧
      ∀ b, Get F i b → ∀ x, x ∈ₘ b → ¬ Sub u x

theorem trajectory (Z : ZF M) (hw : Omega w) (hW : Graph W w)
    (hWr : ∀ s, (∃ i, Get W i s) ↔ Word s w) (hF : Graph F w)
    (hn : ∀ i b, Get F i b → Nowhere b c w) (hz : EmptySet z) (hzw : z ∈ₘ w)
    (hs : Word s w) :
    ∃ R, Graph R w ∧ At W R z s ∧ (∀ i, i ∈ₘ w → ∃ t, At W R i t) ∧ Advances W R F := by
  obtain ⟨d,hd⟩ := Z.product w w
  obtain ⟨f,hf,he⟩ := step_map Z hw hW hWr hF hn hd
  obtain ⟨l,hl⟩ := (hWr s).mpr hs
  obtain ⟨p,hp⟩ := Z.op z l
  obtain ⟨R,hR,hc⟩ := Pairing.iterate Z hw hz hzw (hd.get hzw (hW.domain hl) hp) hf
  have init : At W R z s := ⟨p,l,hc.1,hp,hl⟩
  have step : Advances W R F := by
    rintro i j t ⟨a,m,ha,ham,ht⟩ hj
    obtain ⟨q,hq⟩ := hf.total (hR.range ha)
    obtain ⟨i',m',j',k,ha',hq',hj',hfirst⟩ := he a q hq
    obtain ⟨rfl,rfl⟩ := ham.inj ha'
    have ej := BM.succ_eq Z hj' hj
    subst j'
    obtain ⟨t',u,b,ht',hu,hb,hsub,hget,hav⟩ := hfirst.1
    have et := hW.2.2 _ _ _ ht' ht
    subst t'
    refine ⟨u,⟨q,k,hc.2 i j a q ha hj hq,hq',hu⟩,hsub,hget,?_⟩
    intro b' hb'
    have eb := hF.2.2 _ _ _ hb' hb
    subst b'
    exact hav
  refine ⟨R,hR.1,init,?_,step⟩
  refine hw.induct Z (fun e => ∃ t, At (e (param W)) (e (param R)) (e arg) t) ?_ ?_ ?_
  · apply D.ex; apply atD
  · intro i hi
    have e := Z.uniqEmpty hi hz
    subst i
    exact ⟨s,init⟩
  · rintro i j _ hj ⟨t,ht⟩
    obtain ⟨u,hu,_⟩ := step i j t ht hj
    exact ⟨u,hu⟩

theorem monotone (Z : ZF M) (hw : Omega w) (hW : Graph W w) (hR : Graph R w)
    (total : ∀ i, i ∈ₘ w → ∃ t, At W R i t) (step : Advances W R F) :
    ∀ j, j ∈ₘ w → ∀ t, At W R j t → ∀ i s, i ∈ₘ j → At W R i s → Sub s t := by
  refine hw.induct Z (fun e => ∀ t, At (e (param W)) (e (param R)) (e arg) t →
    ∀ i s, i ∈ₘ e arg → At (e (param W)) (e (param R)) i s → Sub s t) ?_ ?_ ?_
  · apply D.all; apply D.imp; apply atD; apply D.all; apply D.all
    apply D.imp; apply D.atom; apply D.imp; apply atD; apply D.sub
  · intro j hj _ _ i _ hi _
    exact (hj i hi).elim
  · intro k j hk hj ih t ht i s hi hs
    obtain ⟨v,hv⟩ := total k hk
    obtain ⟨u,hu,hvu,_⟩ := step k j v hv hj
    have e := hu.unique hW hR ht
    subst u
    rcases (hj i).mp hi with h | rfl
    · exact BM.sub_trans (ih v hv i s h hs) hvu
    · have e := hs.unique hW hR hv
      subst s
      exact hvu

#check trajectory
#check monotone
#print axioms atD
#print axioms At.unique
#print axioms At.domain
#print axioms At.word
#print axioms trajectory
#print axioms monotone
end IU.SmallTests.BaireCat
