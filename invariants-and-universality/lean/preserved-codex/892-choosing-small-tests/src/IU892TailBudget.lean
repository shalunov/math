import IU892BudgetStages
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
variable {Q X' L Y D' : X}

include Z hw hc hm in
theorem tail_budget (m : N B) (hf : Graph F w)
    (cost : ∀ i : N B, ∀ b, Get F i.v b → BorelSet b c w ∧ Budget mu b (pow (S i)).v)
    (t : TailOf a F m.v w) : BorelSet a c w ∧ Budget mu a m.v := by
  obtain ⟨z,hz⟩ := Z.empty
  have nz := (empty_closed_null Z hw hc hm hz).2
  obtain ⟨G,hg,u,r⟩ := tail_pad Z hf t hz
  have earlier (i b : X) (e : Get G i b) (h : i ∈ₘ m.v) : EmptySet b := by
    rw [((r _ _ e).resolve_right (fun v => v.1 h)).2]
    exact hz
  have bills (i : N B) (b : X) (e : Get G i.v b) :
      BorelSet b c w ∧ Budget mu b (pow (S i)).v := by
    rcases r _ _ e with ⟨_,rfl⟩|⟨_,v⟩
    · exact ⟨nz.1,fun _ _ => null_avoid hm nz⟩
    exact cost i _ v
  have bo (i b : X) (g : Get G i b) := (bills ⟨i,hg.domain g⟩ b g).1
  refine ⟨BorelSet.seq u hg bo,?_⟩
  obtain ⟨V,hv,inc,st⟩ := borel_stages Z hw hg bo hz nz.1
  have su : SeqUnion a V w := by
    intro x; rw [u x]
    constructor
    · rintro ⟨i,b,iw,g,xb⟩
      obtain ⟨j,sj⟩ := Z.succ i
      have jw := hw.1.2 i j iw sj
      obtain ⟨l,p⟩ := hv.2.1 j jw
      exact ⟨j,l,jw,p,((st _ _ p).1 _).mpr (.inr ⟨i,b,BM.succ_hit sj,g,xb⟩)⟩
    rintro ⟨j,l,_,p,xl⟩
    obtain ⟨i,b,_,g,xb⟩ := ((st _ _ p).1 x |>.mp xl).resolve_left (hz x)
    exact ⟨i,b,hg.domain g,g,xb⟩
  intro o ho
  obtain rfl := uniq_one Z hw ho
  intro pos
  have hprob := hm
  obtain ⟨s,hs,_,_,_,_,_,cont⟩ := hprob
  have l : MapTo V w s := ⟨hv,fun _ _ e => (hs _).mpr (st _ _ e).2⟩
  obtain ⟨j,b,e,p⟩ := (cont V a _ _ l inc su (pos.ratCode hm)).mp pos
  let i : N B := ⟨j,hv.domain e⟩
  rcases IU823FO.total m i with mi|im
  · obtain ⟨k,lt,le⟩ := (credit_read Z hw _ _).mp
      (stage_credit Z hw hc hm m hz hg earlier bo (fun x y y' => (bills x y y').2) hv st i mi e)
    refine lt (pos_le Z hw hm (pow_pos i) ?_ p)
    rw [times_one,times_comm k m]
    exact IU823FO.ll (times_le k (.inr (pow_above m)))
      (by rw [times_comm]; exact IU823FO.ll (times_le _ (.inr (IU823FO.next _))) le)
  have eb : EmptySet b := by
    intro x xb
    obtain ⟨k,y,kj,f,xy⟩ := ((st j b e).1 x |>.mp xb).resolve_left (hz x)
    exact earlier _ _ f (hw.transitive Z m.ok _ im _ kj) x xy
  exact null_avoid hm (empty_closed_null Z hw hc hm eb).2 p

#print axioms tail_budget
end IU892Transfer
