import Across824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {B : Sets.{u}} (j : Inner M B) {p q b r : M.obj}
def violation (s : Program M) (b p r : M.obj) (diagonal sign : Bool) :=
  ∃ x, real M x ∧ (across M p x (Bad.input M diagonal x r) ↔ sign = true) ∧
    ∀ n, nat M n → run s b x n

theorem witness_iff (a : absoluteness M p q) (rr : real B (j.i r)) (s : Program B)
    (d sign : Bool) :
    witness s (j.i b) (j.i q) (j.i r) d sign ↔ violation s (j.i b) (j.i p) (j.i r) d sign := by
  have g (x : B.obj) (rx : real B x) : real B (Bad.input B d x (j.i r)) := by
    cases d
    · exact rr
    · exact rx
  exact ⟨fun ⟨x,rx,e,t⟩ => ⟨x,rx,(a j rx (g x rx)).symm.trans e,t⟩,
    fun ⟨x,rx,e,t⟩ => ⟨x,rx,(a j rx (g x rx)).trans e,t⟩⟩

def degreeSearch (b p r : M.obj) (d sign : Bool) :=
  ∀ s : Program M, program s → ∃ c, real M c ∧
    ((∃ x, Tree.projection M c x) ↔ violation s b p r d sign) ∧
    ((∃ x, Tree.projection B (j.i c) x) ↔
      violation (Run.up j s) (j.i b) (j.i p) (j.i r) d sign) ∧
    ((¬ violation s b p r d sign) → ∃ E G, records M c E ∧ records B (j.i c) (j.i E) ∧
      Rank.ranking M M.omega E G ∧ Rank.ranking B B.omega (j.i E) (j.i G)) ∧
    ((¬ violation (Run.up j s) (j.i b) (j.i p) (j.i r) d sign) ↔ ¬ violation s b p r d sign)

theorem ranked (cq : code M q) (a : absoluteness M p q) (rb : real M b) (rr : real M r)
    (d sign : Bool) : degreeSearch j b p r d sign := by
  intro s ps
  have i : witness s b q r d sign ↔ violation s b p r d sign :=
    witness_iff (same j.inside) (b := b) (r := r) a rr s d sign
  have v := witness_iff j (b := b) (r := r) a ((j.real_iff r).mpr rr) (Run.up j s) d sign
  obtain ⟨c,rc,t,u,e⟩ := cone_graph j ps cq rb rr d sign
  exact ⟨c,rc,t.trans i,u.trans v,fun f => e (mt i.mp f),
    (not_congr v.symm).trans ((same_program j ps cq rb rr d sign).trans (not_congr i))⟩

def above (M : Sets.{u}) (b p r : M.obj) (d sign : Bool) :=
  ∀ x, real M x → tle M b x → (across M p x (Bad.input M d x r) ↔ sign = true)

theorem empty_iff (b p r : M.obj) (d sign : Bool) :
    above M b p r d sign ↔ ∀ s : Program M, program s → ¬violation s b p r d (!sign) := by
  constructor
  · rintro a s ⟨nl,mo,mr,mj,mk⟩ ⟨x,rx,t,w⟩
    have e := (a x rx ⟨_,_,_,_,_,nl,mo,mr,mj,mk,w⟩).symm.trans t
    cases sign <;> simp at e
  · rintro a x rx ⟨l,o,g,u,v,nl,mo,mg,mu,mv,t⟩
    have e := a ⟨l,o,g,u,v⟩ ⟨nl,mo,mg,mu,mv⟩
    have f : ¬(across M p x (Bad.input M d x r) ↔ (!sign) = true) :=
      fun k => e ⟨x,rx,k,t⟩
    cases sign <;> simp_all

theorem readback {d sign : Bool} (ranks : degreeSearch j b p r d (!sign)) :
    above B (j.i b) (j.i p) (j.i r) d sign ↔ above M b p r d sign := by
  rw [empty_iff,empty_iff]
  constructor
  · intro a s ps
    obtain ⟨_,_,_,_,_,t⟩ := ranks s ps
    exact t.mp (a _ (program_up j ps))
  · intro a t pt
    obtain ⟨s,ps,rfl⟩ := Run.back j pt
    obtain ⟨_,_,_,_,_,e⟩ := ranks s ps
    exact e.mpr (a s ps)
end Brief824.Degree
