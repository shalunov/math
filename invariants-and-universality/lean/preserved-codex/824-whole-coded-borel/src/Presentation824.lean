import CoinForcing824
import IU11121Presentation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)
open Syntax
theorem positive_carrier {M : Sets.{0}} (m : ZF M) :
    ∃ A, ∀ p, M.mem p A ↔ condition M p := by
  obtain ⟨G,t⟩ := internal_order m
  obtain ⟨C,u⟩ := code_domain m
  obtain ⟨q,cq,b⟩ := bottom m
  obtain ⟨A,v⟩ := m.separation (neg (cell 1 0 2)) (push G fun _ => q) C
  refine ⟨A,fun p => ?_⟩
  rw [v,u,neg_ok,cell_ok _ m]
  change (_ ∧ ¬M.atPair G p q) ↔ _
  rw [t]
  constructor
  · rintro ⟨cp,n⟩
    exact ⟨cp,fun f => n ⟨cp,cq,null_sub f fun _ _ r => r.1⟩⟩
  · rintro ⟨cp,n⟩
    exact ⟨cp,fun f => n (null_sub f.2.2 fun x rx e => ⟨e,b x rx⟩)⟩
include h z in
theorem presentation_exists : Nonempty (IU11121.Extension.Presentation (coinOrder (V:=V) h z)) := by
  obtain ⟨A,a⟩ := positive_carrier h
  obtain ⟨G,t⟩ := internal_order h
  let r := someQ (someQ (both (ord 2 1 0) (both (.mem 1 3) (both (.mem 0 3) (cell 4 1 0)))))
  obtain ⟨E,e⟩ := h.separation r (push A fun _ => G) (V.power (V.power A))
  refine ⟨⟨A,E,a,?_⟩⟩
  intro p q
  rw [Sets.atPair,e]
  simp only [r,some_ok,both_ok,mem_ok,ord_ok _ h,cell_ok _ h,push]
  constructor
  · rintro ⟨_,_,_,u,c,d,l⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj u
    exact ⟨(a _).mp c,(a _).mp d,((t _ _).mp l).2.2⟩
  · rintro ⟨c,d,l⟩
    have x := (a _).mpr c
    have y := (a _).mpr d
    exact ⟨h.ordered_in x y,p,q,rfl,x,y,(t p q).mpr ⟨c.1,d.1,l⟩⟩

noncomputable def coinPresentation : IU11121.Extension.Presentation (coinOrder (V:=V) h z) :=
  Classical.choice (presentation_exists h z)
end Brief824.Degree
