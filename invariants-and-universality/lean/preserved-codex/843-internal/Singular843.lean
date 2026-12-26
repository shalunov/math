import Raw843
import Normalize843
open IU823FO IU16410
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4200
open IU842 (G NN Mass mass sub law prob allY leM rep bor)

def Singular (M : Model.{u}) (Y q ν : M.obj) :=
  ∀ n, rep M.empty M.omega (C M) Y q n → leM n ν → G n Y M.empty

theorem singular_or_rep (ad : AD M) {Y q τ m : M.obj}
    (hq : Maps M (C M) Y q) (hc : IU842.ontoCount M.omega Y q)
    (p : prob M.empty M.omega (allY Y) Y τ) (raw : NoRawHit M m q τ) :
    rep M.empty M.omega (C M) Y q τ ∨
    ∃ ν, prob M.empty M.omega (allY Y) Y ν ∧ NoRawHit M m q ν ∧ Singular M Y q ν := by
  let h := sameZF M
  have fq := (maps842 _ _ _).mpr hq
  have cantor := M.power_spec M.omega
  obtain ⟨R,rR,bd,best⟩ := (comparisons ad hq hc p).1
  obtain ⟨t,lt,v⟩ := remainder_law h rR.1 p.1 bd
  by_cases z : mass h t Y = 0
  · have eq : R = τ := by
      apply h.lawEq rR.1 p.1
      intro A ax
      have le := h.massMono lt ax (.refl _)
      have za := le_antisymm (le.trans z.le) (Mass.nn _)
      rw [← v A ax,za,add_zero]
    exact .inl (eq ▸ rR)
  have le (A) (ax : sub A Y) : mass h t A ≤ mass h τ A :=
    (le_add_of_nonneg_left (Mass.nn _)).trans (v A ax).le
  obtain ⟨ν,pν,d,pd,s⟩ := normalize h lt ((le Y (.refl _)).trans (h.massOne p).le)
    (lt_of_le_of_ne (Mass.nn _) (Ne.symm z))
  refine .inr ⟨ν,pν,nohit_scaled raw p.1 pν.1 pd (fun A ax => (s A ax).trans (le A ax)),?_⟩
  intro n rn bn
  obtain ⟨b,pb,_⟩ := h.lawPortionExists rn.1 pd
  have rb := h.repPortion (sameAD ad) cantor fq rn pd pb
  have hb := ((h.lawPortionIff rn.1 pd).mp pb).2
  obtain ⟨u,ru,hu⟩ := h.sumRep (sameAD ad) cantor fq rR rb
  have bu : leM u τ := by
    apply (h.massLe ru.1 p.1).mpr
    intro A ax
    rw [hu _ ax,hb _ ax,← v _ ax]
    exact add_le_add le_rfl ((Mass.divMono pd ((h.massLe rn.1 pν.1).mp bn A ax)).trans (s _ ax))
  have e := (h.massLe ru.1 rR.1).mp (best u ru bu) Y (.refl _)
  rw [hu _ (.refl _),hb _ (.refl _)] at e
  have zero : (mass h n Y).divN pd ≤ 0 := by
    apply le_of_add_le_add_left (a:=mass h R Y)
    rwa [add_zero]
  have eq := ((mass h n Y).divZeroIff pd).mp (le_antisymm zero (Mass.nn _))
  have a := h.atMass rn.1 (sub.refl Y)
  rw [eq] at a
  exact a

theorem raw_probability (ad : AD M) {Y q τ : M.obj}
    (hq : Maps M (C M) Y q) (p : prob M.empty M.omega (allY Y) Y τ)
    (repτ : rep M.empty M.omega (C M) Y q τ) :
    ∃ ρ, prob M.empty M.omega (bor M.omega (C M)) (C M) ρ ∧
       ∀ a r, G τ a r → ∃ A, IU842.inverseImage q a A ∧ IU842.completed M.empty ρ A r := by
  let h := sameZF M
  have fq := (maps842 _ _ _).mpr hq
  obtain ⟨_,u,lu,pu⟩ := (h.rep_iff_lifted (sameAD ad) (M.power_spec M.omega) fq).mp repτ
  obtain ⟨ρ,lρ,restrict⟩ := h.forgetBorel lu
  obtain ⟨v,ov,yv⟩ := p.2
  have full := (h.borelField (C M))
  have up := pu _ _ _ (IU842.ZF.invFull fq) yv
  have cc := full.full
  refine ⟨ρ,⟨lρ,v,ov,(restrict _ _).mpr ⟨cc,up⟩⟩,?_⟩
  intro a r ar
  obtain ⟨A,ia⟩ := h.inverseExists fq a
  have subA := IU842.ZF.invSub fq ia
  obtain ⟨b,L,H,lb,hb,la,ah⟩ := h.rawBrackets (sameAD ad) (M.power_spec M.omega) lρ subA
  have rr := pu a A r ia ar
  have e := h.antisymm (h.lawMono (h.fullField _) lu ((restrict _ _).mp lb).2 rr la)
    (h.lawMono (h.fullField _) lu rr ((restrict _ _).mp hb).2 ah)
  subst b
  exact ⟨A,ia,(h.brackets_iff_completed full lρ subA).mp ⟨L,H,lb,hb,la,ah⟩⟩
end IU843FO
