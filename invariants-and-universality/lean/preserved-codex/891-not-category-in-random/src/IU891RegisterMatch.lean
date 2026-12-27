import IU891RegisterStep

/-! Agreement on the whole accessed register window. In particular a
    transition in a lawful trace cannot be a halt or an invalid fetch. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
namespace IU891.Simulation
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

variable {p r s l w : M.obj} {len code st i input : N M}

def Tracks (code st : N M) (r : M.obj) :=
  ∀ j : N M, j < width code → M.mem (M.ordered j.v (look (hi st) j).v) r

theorem tracks_initial (code : N M) (h0 : edge r M.empty input.v)
    (h : ∀ a, M.mem a M.omega → a ≠ M.empty → edge r a M.empty) :
    Tracks code (initial code input) r := by
  intro j hj
  have d : Inside (fun k : N M => if k = 0 then input else 0) :=
    graph_exists (by fd)
  rw [initial,hi_cp,look_tab d hj]
  by_cases e : j = 0
  · rw [ite_eq_left e,e]
    exact edge_mem.mp h0
  · rw [ite_eq_right e]
    exact edge_mem.mp (h j.v j.ok (fun t => e (N.ext t)))

theorem Tracks.write {v : N M} (h : Tracks code st r) (k : Change r s i.v v.v)
    (y : N M) : Tracks code (cp y (writeReg code st i v)) s := by
  intro j hj
  have d : Inside (fun x => if x = i then v else look (hi st) x) :=
    graph_exists (by fw)
  rw [hi_cp,writeReg,look_tab d hj]
  by_cases e : j = i
  · rw [ite_eq_left e,e]
    exact edge_mem.mp k.1
  · rw [ite_eq_right e]
    exact edge_mem.mp (k.2 j.v _ (fun t => e (N.ext t)) (edge_mem.mpr (h j hj)))

theorem Tracks.keep (h : Tracks code st r) (n : N M) : Tracks code (cp n (hi st)) r := by
  intro j hj
  rw [hi_cp]
  exact h j hj

theorem dec_iff (v : N M) (e : Internal884.IsSucc w v.v) :
    v ≠ 0 ∧ w = (pred v).v := by
  rcases casesN v with rfl|⟨a,rfl⟩
  · exact (Internal884.succ_ne_zero w (Internal884.succ_eq e).symm).elim
  · rw [pred_s]
    exact ⟨sn _,Internal884.succ_inj (Internal884.succ_eq e).symm⟩

theorem succ_injective (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
theorem one_succ : (1 : N M) = S 0 := rfl

theorem advance_spec {oracle : Real M}
    (g : Internal884.Graph p len.v Internal884.Instruction)
    (mr : MapOn r M.omega M.omega) (h : Tracks (binary M p len) st r)
    (step : Internal884.Step p oracle.v (M.ordered (lo st).v r) (M.ordered l s)) :
    halt (binary M p len) st ≠ 0 ∧
    (lo (advance (binary M p len) oracle st)).v = l ∧
    Tracks (binary M p len) (advance (binary M p len) oracle st) s := by
  obtain ⟨a,r',b,s',t,i',y',n',v,hc,hd,atp,ev,branch⟩ := step
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) (op_spec.mp hc)
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) (op_spec.mp hd)
  obtain ⟨u,i,y,n,rfl,rfl,rfl,rfl,hl,hi',ec⟩ := fetch_spec (l:=lo st) g atp
  have hv := mr.2.2 _ _ _ ev (edge_mem.mpr (h i hi'))
  subst v
  simp only [halt,tag,advance,hl,ite_true,ec,lo_cp,hi_cp,hi']
  rcases branch with ⟨e,rfl,w,ew,change⟩|⟨e,k⟩|⟨e,rfl,k⟩
  · have eu : u = S 1 := N.ext e
    rw [(ReverseZF.succ_iff M _ _).mp ew] at change
    simp only [eu,one_succ,succ_injective,sn,↓reduceIte,lo_cp,ne_eq,not_false_eq_true,
      true_and]
    exact h.write (v:=S (look (hi st) i)) change y
  · have eu : u = S (S 1) := N.ext e
    simp only [eu,one_succ,succ_injective,sn,↓reduceIte,ne_eq,not_false_eq_true,true_and]
    rcases k with ⟨ez,rfl,rfl⟩|⟨rfl,w,ew,change⟩
    · rw [ite_eq_left (show look (hi st) i = 0 from N.ext ez),lo_cp]
      exact ⟨rfl,h.keep _⟩
    · obtain ⟨ne,rfl⟩ := dec_iff (look (hi st) i) ew
      rw [ite_eq_right ne,lo_cp]
      exact ⟨rfl,h.write change _⟩
  · have eu : u = S (S (S 1)) := N.ext e
    simp only [eu,one_succ,succ_injective,sn,↓reduceIte,ne_eq,not_false_eq_true,true_and]
    rcases k with ⟨yes,rfl⟩|⟨no,rfl⟩
    · change M.mem (look (hi st) i).v oracle.v at yes
      rw [bit,ite_eq_left yes,ite_eq_right (show (1:N M) ≠ 0 from sn _),lo_cp]
      exact ⟨rfl,h.keep _⟩
    · change ¬ M.mem (look (hi st) i).v oracle.v at no
      rw [bit,ite_eq_right no,ite_eq_left rfl,lo_cp]
      exact ⟨rfl,h.keep _⟩

end IU891.Simulation
