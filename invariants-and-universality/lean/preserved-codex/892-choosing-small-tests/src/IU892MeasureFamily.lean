import IU892CheapLimit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)

def ReadGroup (A J W mu n H c w i V : X) := BankAt V w ∧
  ∃ R d, Get W i d ∧ Slice R A J i w ∧ CheapBank R V mu n c w d H

theorem groupD {α : Type*} (A J W mu n H c w i V : α) :
    D fun e : α → X => ReadGroup (e A) (e J) (e W) (e mu) (e n) (e H) (e c) (e w) (e i) (e V) := by
  unfold ReadGroup
  apply D.conj; apply D.BankAt; apply D.ex; apply D.ex; apply D.conj; apply D.Get
  apply D.conj; apply sliceD; apply cheapBankD

theorem powers : ∃ W, Graph W w ∧ ∀ i : N B, Get W i.v (pow i).v := by
  have v : IU823FO.Inside (M:=B) pow :=
    IU823FO.graph_exists (IU821FO.stretchD (IU823FO.Num.const 1)
      (IU823FO.Num.norm (IU823FO.V.root _)))
  exact ⟨_,(graph_map Z hw v.graph).1,graph_at Z hw v.graph⟩

theorem measure_family (Z : ZF X) (mu n c H : X) (hW : Graph W w)
    (hJ : ListsPairs J w) (inj : InjectiveOn J) (hA : BankAt A w) :
    ∃ F, Graph F w ∧ ∀ i V, Get F i V → ReadGroup A J W mu n H c w i V := by
  refine build Z w (fun e => ReadGroup (e (par A)) (e (par J)) (e (par W)) (e (par mu))
    (e (par n)) (e (par H)) (e (par c)) (e (par w)) (e fstV) (e sndV))
    (by apply groupD) ?_
  intro i iw
  obtain ⟨d,l⟩ := hW.2.1 _ iw
  obtain ⟨R,p⟩ := slice Z hJ inj hA iw
  have hR := p.bank Z hJ hA iw
  obtain ⟨V,v,u⟩ := cheap_bank Z mu n c d H hR
  refine ⟨V,⟨cheap_valid Z hR v,R,d,l,p,v⟩,?_⟩
  rintro V' ⟨_,R',d',e,t,y⟩
  obtain rfl := hW.2.2 _ _ _ e l
  obtain rfl := t.unique Z hJ hA iw p
  exact u _ y

include hc hm ad in
theorem measure_choices (hp : Prefix P m c w) (sm : Succ m n) (last : Get P n mu)
    (hJ : ListsPairs J w) (hA : BankAt A w) (hH : PowerOf H n c)
    (hW : Graph W w) (ev : ∀ i : N B, Get W i.v (pow i).v)
    (f : Graph F w) (code : ∀ i V, Get F i V → ReadGroup A J W mu n H c w i V)
    (lim : Limiting P m A c w) (prev : SelectAt P n c w) :
    ∃ G K, Graph G w ∧ Graph K w ∧
    ∀ i V g h, Get F i V → Get G i g → Get K i h → Selected P n V g h c w := by
  apply grouped_choices Z hw ad prev f (fun i v e => (code i v e).1)
  intro i v g
  have t := f.domain g
  obtain ⟨_,r,d,e,u,l⟩ := code _ _ g
  obtain rfl := hW.2.2 _ _ _ e (ev ⟨i,t⟩)
  exact cheap_limit Z hw hc hm ad (pow_pos _) hp sm last (u.bank Z hJ hA t) hH l
    (u.limiting Z hw hJ hA t hp.1 lim)

#print axioms measure_choices
end IU892Transfer
