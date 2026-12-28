import IU1712Rows
/-! Exact transfer from arbitrary public families to internal roster families. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)

def PublicCover (m : Arrow) (N L I : ZFSet.{u}) : Prop :=
  ∃ F ∈ N, Relative.Covers N (kind m) L I F

theorem getHost (f : Hosts N (kind m) L I F) (hi : a ∈ I) (p : Relative.At N F a X D) :
    Guest N (kind m) L X D := by
  obtain ⟨⟨_,_,fn⟩,entries⟩ := f
  obtain ⟨Y,_,H,_,⟨_,_,rfl,t⟩,g⟩ := entries _ hi
  obtain ⟨_,_,rfl,k⟩ := p
  obtain ⟨rfl,rfl⟩ := pair_inj.mp ((fn.2 _ hi).unique t k)
  exact hostIff.mp g

/-- Relative.At is the lookup of one row of the original graph-valued function. -/
def Candidate (m : Arrow) (N L F i H : ZFSet.{u}) : Prop :=
  Guest N (kind m) L L H ∧ ∃ X ∈ N, ∃ D ∈ N, Relative.At N F i X D ∧
    ∃ E ∈ N, Relative.Embedding N (kind m) X D L H E

variable {A : Type (u+1)} {c : Env N A}
include U in
def candidateTest (m : Arrow) {l f i h : A → ZFSet.{u}} (hl : Slot c l) (hf : Slot c f)
    (hi : Slot c i) (hh : Slot c h) :
    Test c (fun w => Candidate m N (l w) (f w) (i w) (h w)) :=
  (Test.Guest U (kind m) hl hl hh).and
    (Test.ex (Test.ex ((Test.At U hf.up.up hi.up.up Slot.new.up Slot.new).and
      (Test.ex (Test.Embedding U (kind m) Slot.new.up.up Slot.new.up hl.up.up.up hh.up.up.up Slot.new)))))

include U B in
theorem toRoster (hl : L ∈ N) (hi : I ∈ N) (bank : Pow N (prod L L) K)
    (list : Listed N K) (hit : PublicCover m N L I) :
    Code.RosterCovers m N omega L I := by
  obtain ⟨F,hf,f,h⟩ := hit
  have hv := two hl hf
  obtain ⟨T,ht,_,rel⟩ := cutPairs U hi bank.1 hv (d := Candidate m N L F)
    (candidateTest U m (parameter hv 0).up.up (parameter hv 1).up.up Slot.new.up Slot.new)
  obtain ⟨R,hr,sub,keep,choose⟩ := chooseRows U hi bank.1 ht list
  have look (i H : ZFSet.{u}) (e : pair i H ∈ R) :
      i ∈ I ∧ H ∈ N ∧ Legal m N omega L L H := by
    obtain ⟨i',h',g,_⟩ := (rel i H).mp (keep _ _ e)
    have hh := U.down bank.1 h'
    exact ⟨i',hh,((legalIff U B m hl hl hh).mp g).1⟩
  have unique (i : ZFSet.{u}) (h' : i ∈ I) : ∃! H, pair i H ∈ R := by
    apply choose i h'
    obtain ⟨X,hX,D,hd,p,g⟩ := f.2 i h'
    obtain ⟨H,hh,d,E,he,k⟩ := normalize U B hl hX hd (hostIff.mp g)
    have s := ((legalIff U B m hl hX hd).mp (hostIff.mp g)).1.1
    have hK := (bank.2 H).mpr ⟨hh,fun _ e => mem_prod.mpr (d.1.1 _ e)⟩
    exact ⟨_,hK,(rel _ _).mpr ⟨h',hK,full U B hl hh d,X,hX,D,hd,p,
      encodeMap U B hX hd hl hh s d.1 he k⟩⟩
  refine ⟨R,hr,⟨?_,fun _ h' _ _ _ _ p q => (unique _ h').unique p q⟩,?_⟩
  · intro z hz
    obtain ⟨i,h',H,_,rfl⟩ := mem_prod.mp (sub hz)
    exact ⟨i,h',H,(look _ _ hz).2.1,rfl,(look _ _ hz).2.2⟩
  intro D hd d
  obtain ⟨i,h',X,hX,J,hj,E,he,p,k⟩ := h _ hl D hd (full U B hl hd d)
  obtain ⟨H,iH,_⟩ := unique _ h'
  obtain ⟨_,hh,g⟩ := look i H iH
  obtain ⟨_,_,_,Y,_,Z,_,q,R',hr',k'⟩ := (rel _ _).mp (keep _ _ iH)
  have sx := ((legalIff U B m hl hX hj).mp (getHost f h' p)).1.1
  obtain ⟨_,_,rfl,ip⟩ := p
  obtain ⟨_,_,rfl,iq⟩ := q
  obtain ⟨_,_,fn⟩ := f.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp ((fn.2 _ h').unique ip iq)
  exact ⟨_,h',_,hh,iH,composeMap U hl hX hl he hr'
    (decodeMap U B hl hd hX hj d.1 sx k) (decodeMap U B hX hj hl hh sx g.1 k')⟩

end IU1712.Join
end
