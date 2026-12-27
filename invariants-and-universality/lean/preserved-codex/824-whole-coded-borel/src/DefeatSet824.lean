import Maximum824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5100
open IU16410
namespace Brief824.Degree
open Syntax Relative Game Approx
universe u
variable {M : Sets.{u}} (h : ZF M)

namespace DefeatSet

/-- The quantified variable q is a single code for the entire
counterplay map, with its output read at each input r in the domain. -/
def selectsF (w z o b P d q : Nat) : Formula :=
  .all (.imp (mapGraph 0 (w+1) (b+1))
    (.imp (eventF (w+1) (z+1) (o+1) (b+1) (d+1) 0)
      (.all (.imp (ReadSyntax.graph (w+2) (z+2) (o+2) (b+2) (q+2) 1 0)
        (cell (P+2) 1 0)))))

include h
theorem selects_ok (v : Nat → M.obj) (w z o b P d q : Nat)
    (a : v w = M.omega) (u : v z = M.empty) (c : v o = M.one) (e : v b = M.two)
    {p g : M.obj}
    (j : ∀ r x, real M r → real M x → (M.atPair (v P) r x ↔ I M p x r))
    (cd : code M (v d)) (rg : represented M (v q) g) :
    (selectsF w z o b P d q).holds M.mem v ↔
      ∀ r, real M r → event M (v d) r → I M p (M.app g r) r := by
  rw [selectsF,all_ok]
  refine forall_congr' fun r => ?_
  rw [imp_ok,mapGraph_ok h]
  simp only [push,a,e]
  refine imp_congr_right fun rr => ?_
  rw [imp_ok,event_ok h (push r v) (w+1) (z+1) (o+1) (b+1) (d+1) 0 a u c e cd.1 rr]
  refine imp_congr Iff.rfl ?_
  have t (x : M.obj) := ReadSyntax.graph_ok h (push x (push r v))
    (w+2) (z+2) (o+2) (b+2) (q+2) 1 0 a u c e rg.2.1 rr
  have read : Brief824.reads M (v q) r (M.app g r) :=
    ⟨ZF.real_image rg rr,fun i => rg.2.2 _ i rr⟩
  simp only [all_ok,imp_ok,t,cell_ok _ h,push]
  constructor
  · exact fun f => (j _ _ rr read.1).mp (f _ read)
  · intro f x rx
    have eq : x = M.app g r := h.bit_ext rx.1 read.1 fun i ni =>
      (rx.2 i ni).trans (read.2 i ni).symm
    subst x
    exact (j _ _ rr read.1).mpr f

theorem domains {p : M.obj} (cp : code M p) :
    ∃ D, ∀ u, M.mem u D ↔ code M u ∧
      ∃ g, codedMap M g ∧ ∀ r, real M r → event M u r → I M p (M.app g r) r := by
  obtain ⟨P,j⟩ := payoff_graph h cp
  obtain ⟨C,y⟩ := code_domain h
  let v := push M.omega (push M.empty (push M.one (push M.two (push P fun _ => C))))
  let f := someQ (both (.mem 0 7) (selectsF 2 3 4 5 6 1 0))
  obtain ⟨D,t⟩ := h.separation f v C
  refine ⟨D,?_⟩
  intro u
  rw [t,y]
  refine and_congr_right fun cu => ?_
  have k (q g : M.obj) (rg : represented M q g) :=
    selects_ok h (push q (push u v)) 2 3 4 5 6 1 0 rfl rfl rfl rfl j cu rg
  unfold f
  simp only [some_ok,both_ok,mem_ok,push]
  constructor
  · rintro ⟨q,m,s⟩
    obtain ⟨g,rg⟩ := h.read_function ((y _).mp m)
    exact ⟨g,(codedMap_iff _).mpr ⟨q,rg⟩,(k _ _ rg).mp s⟩
  · rintro ⟨g,m,s⟩
    obtain ⟨q,rg⟩ := (codedMap_iff _).mp m
    exact ⟨q,(y _).mpr rg.2.1,(k _ _ rg).mpr s⟩

theorem side_set {p W f : M.obj} (cp : code M p) (w : works M W)
    (E : M.obj) (mf : codedMap M f) (side : Bool) :
    ∃ D, ∀ u, M.mem u D ↔ code M u ∧
      ∃ g, codedMap M g ∧ ∀ r, real M r → event M u r →
        defeat h W E p u (M.app g r) r (M.app f r) side := by
  obtain ⟨d,cd,full⟩ := full_event h
  obtain ⟨q,rf⟩ := (codedMap_iff _).mp mf
  obtain ⟨_,v⟩ := failure_code h cp rf cd w E side
  obtain ⟨c,cc,l⟩ := loss_code h v
  obtain ⟨D,k⟩ := domains h cc
  refine ⟨D,fun u => (k u).trans (and_congr Iff.rfl ?_)⟩
  refine exists_congr fun g => and_congr_right fun mg =>
    forall_congr' fun r => imp_congr_right fun rr => imp_congr_right fun er => ?_
  exact (l _ _ (Word.image mg.1 rr) rr).trans
    (and_congr (iff_of_true (full _ rr) er) Iff.rfl)
end DefeatSet

/-- All domain codes admitting a coded counterplay on one fixed side form
a set, by separation and a binary union. No uniform choice is needed. -/
theorem defeat_set {p W E f : M.obj} (cp : code M p) (w : works M W)
    (_t : turns M E) (mf : codedMap M f) :
    ∃ D, ∀ u, M.mem u D ↔ code M u ∧ ∃ (side : Bool) (g : M.obj),
      codedMap M g ∧ ∀ r, real M r → event M u r →
        Game.defeat h W E p u (M.app g r) r (M.app f r) side := by
  obtain ⟨A,a⟩ := DefeatSet.side_set h cp w E mf false
  obtain ⟨B,b⟩ := DefeatSet.side_set h cp w E mf true
  refine ⟨cup M A B,?_⟩
  intro u
  rw [cup_ok h,a,b]
  constructor
  · rintro (⟨cu,s⟩|⟨cu,s⟩)
    · exact ⟨cu,false,s⟩
    · exact ⟨cu,true,s⟩
  · rintro ⟨cu,side,s⟩
    cases side
    · exact .inl ⟨cu,s⟩
    · exact .inr ⟨cu,s⟩
end Brief824.Degree
