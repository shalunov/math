import IU882EdgeCode
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}


theorem cap (h : Inside x) (n : N M) : ∃ m, ∀ i, i < n → cp i (x i) < m := by
  apply D.ind (r:=fun n => ∃ m, ∀ i, i < n → cp i (x i) < m) _
    ⟨0,fun i e => (lt0 i e).elim⟩ _ n
  · obtain ⟨_,rfl⟩ := h.repr; fd
  intro j e
  obtain ⟨m,k⟩ := e
  refine ⟨plus m (S (cp j (x j))),fun i l => ?_⟩
  rcases ltS.mp l with rfl|u
  · exact tll (next _) (leQ _ _)
  · exact tll (k _ u) (leP _ _)

theorem code_tail (h : Inside x) (k : Inside y) {n : N M}
    (f : ∀ i, n ≤ i → x i = y i) : E0 (code x) (code y) := by
  have g {t : Fn M} (a : Inside t) : Inside (codeFn t) := by
    obtain ⟨_,rfl⟩ := a.repr
    apply graph_exists; unfold codeFn; fd
  obtain ⟨m,u⟩ := cap h n
  obtain ⟨l,v⟩ := cap k n
  refine ⟨plus m l, fun i e => ?_⟩
  rw [code,code,(g h).bit_tape,(g k).bit_tape,codeFn,codeFn]
  rcases split_lt (lo i) n with t|t
  · have a := u _ t
    have b := v _ t
    have p : x (lo i) ≠ hi i := fun d => by
      rw [d,split_all] at a; exact nlt (ll (leP _ _) e) a
    have q : y (lo i) ≠ hi i := fun d => by
      rw [d,split_all] at b; exact nlt (ll (leQ _ _) e) b
    rw [ite_eq_right p,ite_eq_right q]
  · rw [f _ t]

def paint (w t m : N M) := tab (stop w m)
    (fun i => if i < lo w then look w i else cp t (look m i))

theorem dPaint (h : Num A a) (k : Num A b) (l : Num A c) :
    Num A (fun i => paint (a i) (b i) (c i)) := by
  unfold paint stop; apply Num.tab; · fd
  unfold FnV; fw

@[simp] theorem size_paint (w t m : N M) : lo (paint w t m) = stop w m := lo_tab _ _
theorem increase (w t m : N M) : lo w < lo (paint w t m) := by
  rw [size_paint,← size_put]; exact grow _ _
theorem painted {w t m i : N M} (h : i < lo (paint w t m)) :
    look (paint w t m) i = if i < lo w then look w i else cp t (look m i) := by
  rw [size_paint] at h
  exact look_tab (a:=fun i => if i < lo w then look w i else cp t (look m i))
    (graph_exists (by fw)) h
theorem before (w t m : N M) : Pre w (paint w t m) := by
  refine ⟨.inr (increase _ _ _),fun i hi => ?_⟩
  rw [painted (trans hi (increase _ _ _)),ite_eq_left hi]

def rounds (p q : Fn M) := iter 0 (fun i w => paint (paint w 0 (p i)) 1 (q i))
def path (p q : Fn M) := lim (rounds p q)
def result (p q : Fn M) := cls (raw (path p q))

theorem rStep (h : Inside x) (k : Inside y) :
    Step (fun i w => paint (paint w 0 (x i)) 1 (y i)) :=
  fun i w => dPaint (dPaint w (Num.const _) ((FnV.fixed h).call i))
    (Num.const _) ((FnV.fixed k).call i)

variable {p q : Γ → Fn M}
theorem dRounds (h : FnV A p) (k : FnV A q) (e : Num A a) :
    Num A (fun i => rounds (p i) (q i) (a i)) := by
  unfold rounds
  apply Num.iter (Num.const _) e
  have i := (Num.norm (V.last A)).up
  exact dPaint (dPaint (Num.norm (V.last _)) (Num.const _) (h.up.up.call i))
    (Num.const _) (k.up.up.call i)
theorem dPath (h : FnV A p) (k : FnV A q) :
    FnV A (fun i => path (p i) (q i)) :=
  (dRounds h.up k.up (Num.norm (V.last _)).s).look (Num.norm (V.last _))
theorem dResult (h : FnV A p) (k : FnV A q) :
    V A (fun i => result (p i) (q i)) := by
  apply vCls; apply FnV.tape
  have i := Num.norm (V.last A)
  have u := (dPath h k).up
  exact Num.cond ((dRel (u.call i.lo) (u.call i.lo.s)).eq i.hi) (Num.const _) (Num.const _)

theorem rd0 (h : Inside x) (k : Inside y) : rounds x y 0 = 0 := iter_zero _ (rStep h k)
theorem rdS (h : Inside x) (k : Inside y) (i) :
    rounds x y (S i) = paint (paint (rounds x y i) 0 (x i)) 1 (y i) :=
  iter_succ _ (rStep h k) _
theorem rdChain (h : Inside x) (k : Inside y) : Chain (rounds x y) := by
  refine ⟨graph_exists (dRounds (FnV.fixed h) (FnV.fixed k) (by fd)),fun n => ?_,fun n => ?_⟩
    <;> rw [rdS h k]
  · exact trans (increase _ _ _) (increase _ _ _)
  · exact (before _ _ _).trans (before _ _ _)
theorem pathIn (h : Inside x) (k : Inside y) : Inside (path x y) :=
  (dPath (A:=base M) (FnV.fixed h) (FnV.fixed k)).internal M.empty
end IU882.Ray
