import IU882RayWord
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}

variable {first : Prop} {f p q : Fn M}

def other (M : Model.{u}) (first : Prop) : N M := if first then 1 else 0
def Follows (first : Prop) (f p q : Fn M) :=
  ∀ i, if first then p i = f (cp i (history p q i))
    else q i = f (cp (cp i (history p q i)) (p i))

def start (first : Prop) (f : Fn M) :=
  if first then cp 0 (f (cp 0 0)) else
    let m := f (cp (cp 0 0) 0)
    cp (cp 0 (cp 0 m)) m
def update (first : Prop) (f : Fn M) (i u o : N M) :=
  if first then
    let h := cp (lo u) (cp (hi u) o)
    cp h (f (cp (S i) h))
  else
    let m := f (cp (cp (S i) (lo u)) o)
    cp (cp (lo u) (cp o m)) m
def firstWord (first : Prop) (f : Fn M) :=
  if first then paint 0 0 (hi (start first f))
  else paint (paint 0 0 0) 1 (hi (start first f))

theorem dUpdate (first : Prop) (h : Inside f) (l : Num A a) (k : Num A b) (r : Num A c) :
    Num A (fun i => update first f (a i) (b i) (c i)) := by
  obtain ⟨_,rfl⟩ := h.repr
  by_cases t : first <;> simp only [update,t,ite_true,ite_false] <;> fd

theorem replay (e : Inside x) (l : Inside o) (z : x 0 = start first f)
    (k : ∀ i, x (S i) = update first f i (x i) (o i)) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧ Follows first f p q ∧
      ∃ w : Fn M, Chain w ∧ w 0 = firstWord first f ∧
      (∀ i, w (S i) = paint (paint (w i) (other M first) (o i)) (opp (other M first)) (hi (x (S i)))) ∧
      ∀ i j, j < lo (w i) → path p q j = look (w i) j := by
  have a : Inside (fun i => hi (x i)) := (Computes.self e).right.1
  have b : Inside (fun i => lo (x i)) := (Computes.self e).left.1
  by_cases t : first
  · simp only [t,start,update,firstWord,other,opp,ite_true,ite_eq_right nz] at z k ⊢
    let u := fun i => hi (x i)
    have hist := hist_calc a l b (by rw [z,lo_cp]) (by intro i; rw [k,lo_cp])
    let w := fun i => paint (rounds u o i) 0 (u i)
    have wd : Inside w := by
      obtain ⟨_,c⟩ := (show Inside u from a).repr
      obtain ⟨_,d⟩ := l.repr
      unfold w; rw [c,d]
      apply graph_exists
      repeat' first | with_reducible apply dRounds | with_reducible apply dPaint | fo7
    have recw (i) : w (S i) = paint (paint (w i) 1 (o i)) 0 (hi (x (S i))) := by
      unfold w; rw [rdS a l]
    refine ⟨u,o,a,l,?_,w,⟨wd,?_,?_⟩,?_,recw,?_⟩
    · intro i
      simp only [ite_true,u,hist]
      rcases casesN i with rfl|⟨j,rfl⟩
      · rw [z,lo_cp,hi_cp]
      · rw [k,lo_cp,hi_cp]
    · intro i; rw [recw]; exact trans (increase _ _ _) (increase _ _ _)
    · intro i; rw [recw]; exact (before _ _ _).trans (before _ _ _)
    · unfold w; rw [rd0 a l]; unfold u; rw [z,hi_cp]
    · intro i j hj
      have pre : Pre (w i) (rounds u o (S i)) := by rw [rdS a l]; exact before _ _ _
      exact ((rdChain a l).readout (tll hj pre.1)).trans (pre.2 _ hj).symm
  · simp only [t,start,update,firstWord,other,opp,ite_false,ite_true] at z k ⊢
    let v := fun i => if i = (0 : N M) then 0 else o (pred i)
    have vs (i) : v (S i) = o i := by simp only [v,sn,ite_false,pred_s]
    have v0 : v 0 = 0 := ite_eq_left rfl
    have d : Inside v := (Computes.ident.ifz (Computes.kon _) ((Computes.self l).ap
      Computes.ident.prev)).1
    let u := fun i => hi (x i)
    have hist (i) : history v u (S i) = lo (x i) := by
      apply D.ind (r:=fun j => history v u (S j) = lo (x j)) _ _ _ i
      · obtain ⟨_,r⟩ := e.repr
        obtain ⟨_,s⟩ := d.repr
        obtain ⟨_,j⟩ := (show Inside u from a).repr
        rw [s,j,r]; fpure
      · rw [hist_s d a,hist_zero d a,v0]; rw [z,hi_cp,lo_cp]
      · intro j ih
        rw [hist_s d a,ih,vs]
        rw [k,hi_cp,lo_cp]
    let w := fun i => rounds v u (S i)
    have wd : Inside w := ((Computes.self (rdChain d a).internal).ap Computes.ident.succ).1
    have recw (i) : w (S i) = paint (paint (w i) 0 (o i)) 1 (hi (x (S i))) := by
      unfold w; rw [rdS d a,vs]
    refine ⟨v,u,d,a,?_,w,⟨wd,?_,?_⟩,?_,recw,?_⟩
    · intro i
      simp only [ite_false]
      rcases casesN i with rfl|⟨j,rfl⟩
      · rw [hist_zero d a,v0]; unfold u; rw [z,hi_cp]
      · rw [hist,vs]; unfold u; rw [k,hi_cp]
    · exact fun _ => (rdChain d a).more _
    · exact fun _ => (rdChain d a).pre _
    · unfold w; rw [rdS d a,rd0 d a,v0]; rw [z,hi_cp]
    · exact fun _ _ hj => (rdChain d a).readout hj
end IU882.Ray
