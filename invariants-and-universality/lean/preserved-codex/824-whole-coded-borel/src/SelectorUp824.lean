import OpenAbsolute824
import NameVictory824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

variable {N : Sets.{u}} (j : Inner M N) {F : N.obj}
theorem transfer_on (cp : code M p) (m : represented M q f) (v : represented N (j.i q) F)
    (cd : code M d) (w : works M W) :
    (∀ side, rankedSearch j W E p d f F side) ∧
    (chooses j.outside (j.i W) (j.i E) (j.i p) (j.i d) F ↔ chooses j.inside W E p d f) := by
  have a := Game.project j cp m cd w v E
  refine ⟨a,?_⟩
  rw [chooses_iff j.outside (upward j w) v.1,chooses_iff j.inside w m.1,no_counter,no_counter]
  exact forall_congr' fun side => same_counter j (a side)

theorem transfer_ae (cp : code M p) (m : represented M q f) (v : represented N (j.i q) F)
    (cd : code M d) (w : works M W)
    (y : coinNull M (fun x => ¬ selectedOn j.inside W E p d f x)) :
    coinNull N (fun x => ¬ selectedOn j.outside (j.i W) (j.i E) (j.i p) (j.i d) F x) := by
  intro i ni
  obtain ⟨k,nk,rfl⟩ := j.nat_back ni
  obtain ⟨U,s,g⟩ := y _ nk
  obtain ⟨a,b,e⟩ := trim_domain j.inside cd U
  have u : chooses j.inside W E p a f := by
    intro r rr l
    obtain ⟨t,o⟩ := (e M (same j.inside) _ rr).mp l
    exact (Classical.byContradiction fun n => o (g _ rr n) :
      selectedOn j.inside W E p d f r) t
  have z := (transfer_on (E:=E) j cp m v b w).2.mpr u
  refine ⟨_,small_open_up j nk s,?_⟩
  intro x rx l
  exact Classical.byContradiction fun n => l fun t => z _ rx ((e N j x rx).mpr ⟨t,n⟩)

theorem transfer_name (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) (cp : code M p) (cd : code M d)
    (w : works M W) (m : M.Map T M.omega Q) :
    ∃ q f F, namesReal M Q T f ∧ represented M q f ∧ represented N (j.i q) F ∧
      Word.allBasic j.inside f ∧ Word.allBasic j.outside F ∧
      (∀ x, real M x → N.app F (j.i x) = j.i (M.app f x)) ∧
      (∀ side, rankedSearch j W E p d f F side) ∧
      ((¬ refutable j.inside Q V S T W E p d) ↔
        coinNull M (fun r => ¬ selectedOn j.inside W E p d f r)) ∧
      ((¬ refutable j.inside Q V S T W E p d) →
        coinNull N (fun r => ¬ selectedOn j.outside (j.i W) (j.i E) (j.i p) (j.i d) F r)) := by
  obtain ⟨_,q,f,_,_,c,_,u,l,y,_⟩ := read_name j.inside z wo t m
  obtain ⟨F,v⟩ := j.outside.read_function ((j.code_iff _).mpr c)
  obtain ⟨g,k,r⟩ := j.restrict_read v
  obtain rfl := j.inside.unique_read u k
  have i := named_win_iff (E:=E) j.inside z wo t b cp cd w y
  exact ⟨q,_,_,y,u,v,l,(Word.allBasic_iff ..).mpr ((codedMap_iff ..).mpr ⟨_,v⟩),
    r,(transfer_on j cp u v cd w).1,i,fun e => transfer_ae j cp u v cd w (i.mp e)⟩
end Brief824.Degree
