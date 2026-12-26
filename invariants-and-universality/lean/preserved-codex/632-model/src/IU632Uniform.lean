import IU632Prefix
import IU632Bound

/-! Uniform eventual agreement after one common finite extension.
All prefix lengths, word codes and stages are in the model. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {H : Real M → Real M}
open Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

namespace Uniform
variable {n u v w t i j k : N M} {x y : Real M}

/-- Use the first n entries of u (read as bits), then the given tail. -/
def splice (n u : N M) (x : Real M) :=
  tape (fun i => if i < n then look u i else bit x i)

def Ext (n w : N M) (x : Real M) :=
  ∀ i, n ≤ i → i < lo w → bit x i = bool (look w i)

def out (H : Real M → Real M) (n u : N M) (x : Real M) (i : N M) :=
  bit (H (splice n u x)) i

def Fixed (H : Real M → Real M) (n u v w k : N M) :=
  ∀ x, Ext n w x → ∀ j, k ≤ j → out H n u x j = out H n v x j

def Stage (H : Real M → Real M) (n u v i w t : N M) :=
  Pre w t ∧ lo w < lo t ∧ ∃ j, i ≤ j ∧
    ∀ x, Ext n t x → out H n u x j ≠ out H n v x j

def advance (H : Real M → Real M) (n u v i w : N M) :=
  pick 0 (Least (Stage H n u v i w))

section Formula
variable {Γ : Type u} {A : Ctx M Γ}
variable {a b c d e f : Γ → N M} {r : Γ → Real M}

private theorem allR {p : Γ → Real M → Prop}
    (h : D A.up (fun t => p t.1 (view M t.2))) : D A (fun t => ∀ x, p t x) :=
  (D.exR (r:=fun t x => ¬ p t x) h.neg).neg.congr fun _ => by simp

theorem rv_splice (ha : Num A a) (hb : Num A b) (hr : RV A r) :
    RV A (fun t => splice (a t) (b t) (r t)) :=
  FnV.tape (Num.cond ((Num.norm (V.last _)).lt ha.up)
    (hb.up.look (Num.norm (V.last _))) hr.bit)

theorem d_ext (ha : Num A a) (hb : Num A b) (hr : RV A r) :
    D A (fun t => Ext (a t) (b t) (r t)) := by
  unfold Ext
  apply D.allN
  apply D.imp; · fd
  apply D.imp; · fd
  apply Num.eq hr.bit
  fw

theorem num_out (h : Acts H) (ha : Num A a) (hb : Num A b) (hr : RV A r) (hc : Num A c) :
    Num A (fun t => out H (a t) (b t) (r t) (c t)) :=
  (h.rv (rv_splice ha hb hr)).bit.call hc

theorem d_fixed (h : Acts H) (ha : Num A a) (hb : Num A b) (hc : Num A c)
    (hd : Num A d) (he : Num A e) :
    D A (fun t => Fixed H (a t) (b t) (c t) (d t) (e t)) := by
  unfold Fixed
  repeat' first | with_reducible apply allR | with_reducible apply d_ext
                | with_reducible apply num_out h | fo7

theorem d_stage (h : Acts H) (ha : Num A a) (hb : Num A b) (hc : Num A c)
    (hd : Num A d) (he : Num A e) (hf : Num A f) :
    D A (fun t => Stage H (a t) (b t) (c t) (d t) (e t) (f t)) := by
  unfold Stage
  repeat' first | with_reducible apply allR | with_reducible apply d_ext
                | with_reducible apply num_out h | fo7

theorem advance_step (h : Acts H) (n u v : N M) : Step (advance H n u v) := by
  intro Γ A i w hi hw
  unfold advance
  apply Num.pick
  unfold Least
  repeat' first | with_reducible apply d_stage h | fo2

end Formula

theorem bit_splice (n u : N M) (x : Real M) (i : N M) :
    bit (splice n u x) i = if i < n then bool (look u i) else bit x i := by
  have d : Inside (fun i => if i < n then look u i else bit x i) := by
    apply graph_exists
    apply Num.cond
    · fd
    · fw
    · exact (FnV.fixed (bitIn x)).call (Num.norm (V.root M))
  rw [splice,d.bit_tape]
  split
  · rfl
  · exact bit_bool _ _

theorem splice_e0 (n u v : N M) (x : Real M) : E0 (splice n u x) (splice n v x) := by
  refine ⟨n,fun i hi => ?_⟩
  rw [bit_splice,bit_splice,ite_eq_right (nlt hi),ite_eq_right (nlt hi)]

theorem Ext.restrict (h : Ext n t x) (p : Pre w t) : Ext n w x := by
  intro i hi hw
  rw [h i hi (tll hw p.1),p.2 i hw]

theorem Ext.agree (h : Ext n t x) (k : Ext n t y) (u : N M) {m : N M}
    (hm : m ≤ lo t) : Ag (splice n u x) (splice n u y) m := by
  intro i hi
  rw [bit_splice,bit_splice]
  rcases split_lt i n with e|e
  · rw [ite_eq_left e,ite_eq_left e]
  · rw [ite_eq_right (nlt e),ite_eq_right (nlt e),h i e (tll hi hm),k i e (tll hi hm)]

theorem Ext.lengthen (h : Ext n w x) (m : N M) :
    ∃ t, Pre w t ∧ lo w < lo t ∧ m ≤ lo t ∧ Ext n t x := by
  let b := plus (S (lo w)) m
  let t := put w (tab b (bit x))
  have e : lo t = b := by
    rw [show t = put w (tab b (bit x)) from rfl,size_put,stop,lo_tab,
      ite_eq_left (Sle.mp (leP _ _))]
  refine ⟨t,prePut _ _,grow _ _,e.symm ▸ leQ _ _,?_⟩
  intro i hi ht
  rw [look_put ht]
  split
  next lt => exact h i hi lt
  next => rw [look_tab (bitIn x) (e ▸ ht),bit_bool]

/-- A single disagreement persists on a finite extension, by continuity
at the two spliced inputs. -/
theorem force_stage (hc : Cont H) (fail : ¬ Fixed H n u v w i) :
    ∃ t, Stage H n u v i w t := by
  apply Classical.byContradiction
  intro no
  apply fail
  intro x hx j hj
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,ha⟩ := hc (splice n u x) (S j)
  obtain ⟨b,hb⟩ := hc (splice n v x) (S j)
  obtain ⟨t,p,g,size,ht⟩ := hx.lengthen (plus a b)
  apply no
  refine ⟨t,p,g,j,hj,fun y hy eq => ne ?_⟩
  have h₁ := ha _ (ht.agree hy u (ll (leP _ _) size)) j (next _)
  have h₂ := hb _ (ht.agree hy v (ll (leQ _ _) size)) j (next _)
  exact h₁.trans (eq.trans h₂.symm)

theorem advance_spec (h : Acts H) (hc : Cont H) (fail : ¬ Fixed H n u v w i) :
    Stage H n u v i w (advance H n u v i w) := by
  obtain ⟨a,ha⟩ := least_exists (p:=Stage H n u v i w)
    (d_stage h (Num.const _) (Num.const _) (Num.const _) (Num.const _)
      (Num.const _) (Num.norm (V.root M))) (force_stage hc fail)
  have eq : advance H n u v i w = a :=
    pick_spec ha (fun _ e => anti (Least.le e ha.1) (ha.le e.1))
  rw [eq]
  exact ha.1

/-- Otherwise deterministic least-code recursion gives a single internal
limit tail where the two prefix changes have unbounded output disagreements. -/
theorem pair_refine (h : Acts H) (hc : Cont H) (he : Reduces H) (n u v w : N M) :
    ∃ t k, Pre w t ∧ Fixed H n u v t k := by
  apply Classical.byContradiction
  intro fail
  let a := iter w (advance H n u v)
  have step : Step (advance H n u v) := advance_step h n u v
  have inside : Inside a :=
    graph_exists (Num.iter (s:=fun _ => advance H n u v) (Num.const w) (Num.norm (V.root M))
      (step (Num.norm (V.last _).up) (Num.norm (V.last _))))
  have run (i) (hi : Pre w (a i)) : Stage H n u v i (a i) (a (S i)) := by
    change Stage H n u v i (a i) (iter w (advance H n u v) (S i))
    rw [iter_succ _ step]
    exact advance_spec h hc (fun e => fail ⟨_,_,hi,e⟩)
  have pre (i) : Pre w (a i) := by
    apply D.ind (r:=fun i => Pre w (a i)) _ _ _ i
    · rw [← inside.graph.fun_eq]; fpure
    · unfold a; rw [iter_zero _ step]; exact Pre.refl _
    · exact fun j hj => hj.trans (run j hj).1
  have chain : Chain a :=
    ⟨inside,fun i => (run i (pre i)).2.1,fun i => (run i (pre i)).1⟩
  have lim_in : Inside (lim a) := by
    rw [← inside.graph.fun_eq]; apply graph_exists; unfold lim; fw
  let x := tape (lim a)
  have stays (i) : Ext n (a i) x := fun j _ hj =>
    (lim_in.bit_tape j).trans (congrArg bool (chain.readout hj))
  obtain ⟨k,hk⟩ := (he _ _).mpr (splice_e0 n u v x)
  obtain ⟨j,hj,bad⟩ := (run k (pre k)).2.2
  exact bad x (stays _) (hk j hj)

/-- Fibers already treated remain settled after a common extension
and an increase of the output cutoff. -/
theorem Fixed.mono (d : Fixed H n u v w i) (a : Pre w t) (b : i ≤ k) :
    Fixed H n u v t k :=
  fun x hx j hj => d x (hx.restrict a) j (ll b hj)

def Covers (H : Real M → Real M) (n m : N M) :=
  ∃ w k, n ≤ lo w ∧ ∀ i, i < m → Fixed H n (lo i) (hi i) w k

theorem covers (h : Acts H) (hc : Cont H) (he : Reduces H) (n m : N M) :
    Covers H n m := by
  apply D.ind (r:=Covers H n) _ _ _ m
  · unfold Covers
    repeat' first | with_reducible apply d_fixed h | fo2
  · exact ⟨tab n (fun _ => 0),0,.inl (lo_tab _ _).symm,fun i hi => (lt0 i hi).elim⟩
  rintro i ⟨w,k,hn,hw⟩
  obtain ⟨t,j,p,hj⟩ := pair_refine h hc he n (lo i) (hi i) w
  refine ⟨t,plus k j,ll hn p.1,fun r hr => ?_⟩
  rcases ltS.mp hr with rfl|e
  · exact hj.mono (Pre.refl _) (leQ _ _)
  · exact (hw r e).mono p (leP _ _)

theorem splice_eq (e : ∀ i, n ≤ i → bit x i = bit y i) :
    splice n (tab n (bit y)) x = y := by
  apply Real.by_bit
  intro i
  rw [bit_splice]
  rcases split_lt i n with lt|le
  · rw [ite_eq_left lt,look_tab (bitIn y) lt,bit_bool]
  · rw [ite_eq_right (nlt le),e i le]

end Uniform

/-- The bound covers every pair of actual binary n-prefixes, including
at nonstandard n. The final word and cutoff work for all those pairs. -/
theorem tail_refine (h : Acts H) (hc : Cont H) (he : Reduces H) : TailRefine H := by
  intro n
  obtain ⟨w,k,hn,hw⟩ := Uniform.covers h hc he n (S (cp (bound n) (bound n)))
  refine ⟨lo w,w,k,hn,?_⟩
  intro x y hx e j hj
  have f := hw (cp (tab n (bit x)) (tab n (bit y)))
    (ltS.mpr (cp_mono (bound_tab x n) (bound_tab y n)))
  rw [lo_cp,hi_cp] at f
  have t := f x hx j hj
  unfold Uniform.out at t
  rwa [Uniform.splice_eq (x:=x) (y:=x) (fun _ _ => rfl),Uniform.splice_eq e] at t

end InvariantsUniversality.Chapter6.InternalJ
