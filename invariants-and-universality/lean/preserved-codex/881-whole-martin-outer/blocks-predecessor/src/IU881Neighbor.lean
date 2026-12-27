import IU881MotionTests
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable {v u : N M}

theorem cut_offset (a b : N M) : IU823FO.cut (plus a b) a = b := by
  apply D.ind (r:=fun j => IU823FO.cut (plus a j) a = j) _ _ _ b
  · have i := Num.norm (V.root M)
    exact (((Num.const a).add i).cut (Num.const a)).eq i
  · rw [p0,cut_le]
    exact .inl rfl
  intro i h
  rw [ps,cutstep (ltS.mpr (leP a i)),pred_s,h]

def toggled (x : Real M) (a v i : N M) :=
  if i < a then bit x i else bx (bit x i) (look v (IU823FO.cut i a))

theorem toggledV (p : RV A y) (u : Num A i) (v : Num A j) :
    FnV A (fun t => toggled (y t) (i t) (j t)) := by
  have t := Num.norm (V.last A)
  have g := p.up.bit.call t
  exact Num.cond (t.lt u.up) g (g.bx (v.up.look (t.cut u.up)))

def neighbor (l : N M) (m : Nat) (v k : N M) (x : Real M) :=
  Cyl (tape (toggled x (start l m k) v)) (start l m (S k))

theorem neighborV (l : N M) (m : Nat) (u : Num A i) (v : Num A j) (p : RV A y) :
    Num A (fun t => neighbor l m (i t) (j t) (y t)) :=
  cylD (toggledV p (startV l m v) u).tape (startV l m v.s)

theorem toggled_bit (x : Real M) (a v i : N M) :
    bit (tape (toggled x a v)) i = toggled x a v i := by
  have h := (toggledV (A:=base M) (RV.const x) (Num.const a) (Num.const v)).internal M.empty
  rw [h.bit_tape,toggled]
  split
  · exact bit_bool _ _
  exact bx_normal _ _

theorem neighbor_child (l : N M) (m : Nat) (v k : N M) (x : Real M) :
    belowWord m (Cyl x (start l m k)) (neighbor l m v k x) := by
  let a := start l m k
  have h : InCyl (tape (toggled x a v)) (Cyl x a) := by
    apply (own _ _).transfer
    rw [Cyl,lo_tab]
    intro j u
    rw [toggled_bit,toggled,ite_eq_left u]
  rw [neighbor,start_step]
  exact real_leaf m (k:=a) ⟨x,rfl⟩ _ h

theorem neighbor_symbol (l : N M) (v k : N M) (x : Real M) {i : N M} (p : i < width M m) :
    symbol l m k (neighbor l m v k x) i =
      bx (symbol l m k (Cyl x (start l m (S k))) i) (look v i) := by
  rw [neighbor,symbol_bit _ _ p,symbol_bit _ _ p,toggled_bit,toggled,← offset_eq]
  have e : ¬ plus (start l m k) i < start l m k := fun u => ir _ (llt (leP _ _) u)
  change (if plus (start l m k) i < start l m k then _ else _) = _
  rw [ite_eq_right e,start,cut_offset]

theorem actual_child (l : N M) (m : Nat) (k : N M) (x : Real M) :
    belowWord m (Cyl x (start l m k)) (Cyl x (start l m (S k))) := by
  rw [start_step]
  exact real_leaf m (k:=start l m k) ⟨x,rfl⟩ x (own _ _)

theorem neighbor_difference (l : N M) (k : N M) (x : Real M) (p : Level (width M m) v) :
    difference l m k (Cyl x (start l m (S k))) (neighbor l m v k x) v := by
  intro i u
  rw [neighbor_symbol _ _ _ _ u,bxc _ (bx _ _),bxc (symbol _ _ _ _ _),bxlaw]
  rcases vector_bit p u with g|g <;> simp [g]

theorem neighbor_unique (x : Real M) (g : belowWord m (Cyl x (start l m k)) c)
    (o : difference l m k (Cyl x (start l m (S k))) c v) : c = neighbor l m v k x := by
  obtain ⟨y,rfl,h⟩ := child_prefix x g
  obtain ⟨z,f,p⟩ := child_prefix x (neighbor_child l m v k x)
  rw [f]
  apply cyl_eq
  intro i u
  rw [start_step] at u
  rcases split_sum _ _ _ u with t|⟨j,t,rfl⟩
  · exact (h i t).symm.trans (p i t)
  have a := neighbor_symbol l v k x t
  rw [f,← o j t,symbol_bit _ _ t,symbol_bit _ _ t,symbol_bit _ _ t] at a
  rw [bxc _ (bx _ _),bxc (bit x _),bxlaw,bit_bool] at a
  unfold start
  rw [offset_eq]
  exact a.symm

end IU881.Freeze.Block
