import RR.ModelGraph
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

theorem cut_plus (a b : N M) : cut (plus a b) a = b := by
  apply D.ind (r:=fun i => cut (plus i b) i = b) _ _ _ a
  · exact (((Num.norm (V.root M)).add (Num.const _)).cut
      (Num.norm (V.root M))).eq (Num.const _)
  · rw [comm,p0,IU823FO.cut,iter_zero _ psStep]
  intro i h
  rw [sp,cuts,cutstep (ltS.mpr (leP _ _)),pred_s,pred_s,h]

def cat (a b : N M) :=
  tab (plus (lo a) (lo b)) (fun j => if j < lo a then look a j else look b (cut j (lo a)))

theorem catPC (p : Computes (Null M) a) (q : Computes (Null M) b) :
    Computes (Null M) (fun i => cat (a i) (b i)) :=
  Computes.tab (r:=fun i j => if j < lo (a i) then look (a i) j else look (b i) (cut j (lo (a i))))
    (p.left.add q.left)
    (ident.right.iflt (p.ap ident.left).left ((p.ap ident.left).look ident.right)
      ((q.ap ident.left).look (ident.right.cut (p.ap ident.left).left)))

theorem cat_iff (t u : N M) (x : Real M) :
    Shows (cat t u) x ↔ Shows t x ∧ Shows u x := by
  have p : Inside (fun j => if j < lo t then look t j else look u (cut j (lo t))) :=
    graph_exists (by fw)
  unfold Shows cat
  rw [lo_tab]
  constructor
  · intro h
    constructor
    · intro i l
      have k := tll l (leP (lo t) (lo u))
      simpa only [look_tab p k,ite_eq_left l] using h i k
    intro j l
    have k := strictR (lo t) l
    simpa only [look_tab p k,ite_eq_right (nlt (leP _ _)),cut_plus] using h _ k
  rintro ⟨v,w⟩ j l
  rw [look_tab p l]
  rcases split_sum _ _ _ l with h|⟨k,h,rfl⟩
  · rw [ite_eq_left h];exact v _ h
  rw [ite_eq_right (nlt (leP _ _)),cut_plus];exact w _ h

def consAll (f : Fn M) (s : N M) := iter (cp 0 0) (fun i u => cat u (f i)) s

theorem catD {u v : Γ → N M} (p : Num A u) (q : Num A v) :
    Num A (fun z => cat (u z) (v z)) := by
  have t := catPC (M:=M) ident.left ident.right
  simpa only [lo_cp,hi_cp] using (FnV.fixed t.1).call (p.cp q)

theorem all_shows {f : Fn M} (p : Inside f) (s : N M) (x : Real M) :
    Shows (consAll f s) x ↔ ∀ i, i < s → Shows (f i) x := by
  have d : Step (fun i u => cat u (f i)) := fun i u => catD u ((FnV.fixed p).call i)
  apply D.ind (r:=fun k => Shows (consAll f k) x ↔ ∀ i, i < k → Shows (f i) x) _ _ _ s
  · let n := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    apply D.iff (showsD (Num.iter (s:=fun _ i u => cat u (f i)) (Num.const _) n
      (d j.up (Num.norm (V.last _)))) (RV.const _))
    apply D.allN
    exact (j.lt n.up).imp (showsD ((FnV.fixed p).call j) (RV.const _))
  · rw [consAll,iter_zero _ d]
    exact ⟨fun _ i l => (lt0 i l).elim,fun _ i l => (lt0 i (by rwa [lo_cp] at l)).elim⟩
  intro i ih
  rw [show consAll f (S i) = cat (consAll f i) (f i) from iter_succ _ d i,cat_iff,ih]
  constructor
  · rintro ⟨h,l⟩ j t
    rcases ltS.mp t with rfl|k
    · exact l
    exact h _ k
  exact fun h => ⟨fun j l => h j (IU823FO.trans l (next _)),h _ (next _)⟩

end Listing
end RR.Internal
