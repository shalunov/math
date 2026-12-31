import Inverse.Construction
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

theorem triangular (v : Inside a) :
    ∃ f, Inside f ∧ ∀ n, f n = a (cp n (IU823FO.tab n f)) := by
  let step := fun i w => cp (a (cp i (cp i w))) w
  have t : Step step := fun i w => ((FnV.fixed v).call (i.cp (i.cp w))).cp w
  let f := fun i => a (cp i (cp i (iter 0 step i)))
  let n := Num.norm (V.root M)
  have r : Num (base M) (fun x => iter 0 step (asN M x)) :=
    Num.iter (s:=fun _ => step) (Num.const 0) n (t (Num.norm (V.last _)).up (Num.norm (V.last _)))
  have u : Inside f := graph_exists ((FnV.fixed v).call (n.cp (n.cp r)))
  have y (m) : iter 0 step m = stack f m := by
    apply D.ind (r:=fun i => iter 0 step i = stack f i) _ _ _ m
    · obtain ⟨s,e⟩ := u.repr
      obtain ⟨k,h⟩ := v.repr
      unfold step stack
      rw [e,h]
      fw
    · unfold stack
      rw [iter_zero _ t,iter_zero _ (show Step (fun i w => cp (f i) w) from
        fun i w => ((FnV.fixed u).call i).cp w)]
    intro k d
    rw [iter_succ _ t,stack_s u]
    exact congrArg (cp (f k)) d
  refine ⟨f,u,fun i => ?_⟩
  change a (cp i (cp i (iter 0 step i))) = _
  rw [y]; rfl

theorem bx_bit (i j : N M) : IU823FO.bool (bx i j) = bx i j := by
  by_cases u : i = 0 <;> by_cases v : j = 0 <;> simp [IU823FO.bx,u,v]

theorem inverse_delay (g : i < j) (X Y : Real M) :
    ∃ Z, ∀ n, bit Z n = bx (bx (bit X (plus i n)) (bit Y (plus i n))) (lag Z j (plus i n)) := by
  let r := (kon (o:=bit (join X Y)) i).add ident.left
  let d := (Computes.ap (join_l X Y) r).bx (Computes.ap (join_r X Y) r)
  let c := r.iflt (kon j) (kon 0) (ident.right.look (r.cut (kon j)))
  obtain ⟨f,u,h⟩ := triangular (d.bx c).1
  have p (k) : IU823FO.bool (f k) = f k := by
    rw [h k]
    exact bx_bit _ _
  refine ⟨tape f,fun n => ?_⟩
  rw [u.bit_tape,p,h n]
  simp only [lo_cp,hi_cp]
  apply congrArg
  unfold lag
  split
  · rfl
  rename_i v
  rw [look_tab u (earlier g ((total _ _).resolve_right v)),u.bit_tape,p]

theorem share_initial (g : i < j) (P Z : Real M) : Agree (share P Z i) (share P Z j) i := by
  intro n h
  simp only [share,toggle_bit,delay_bit,lag,ite_eq_left h,ite_eq_left (tll h (le_of_lt g))]

theorem bx_inj {a b c d : N M} (p : IU823FO.bool b = b) (q : IU823FO.bool c = c)
    (h : bx (bx a b) d = bx (bx a c) d) : b = c := by
  have u := congrArg (fun x => bx x d) h
  simp only [bxlaw,bx_bit] at u
  rw [bxc a b,bxc a c] at u
  have v := congrArg (fun x => bx x a) u
  simpa only [bxlaw,p,q] using v

/-- Onto the whole clopen of pairs agreeing on their first i bits. -/
theorem range_exact (g : i < j) :
    (∃ P Z, share P Z i = X ∧ share P Z j = Y) ↔ Agree X Y i := by
  constructor
  · rintro ⟨P,Z,rfl,rfl⟩
    exact share_initial g P Z
  intro h
  obtain ⟨Z,u⟩ := inverse_delay g X Y
  let P := toggle X (delay Z i)
  have l : share P Z i = X := toggle_cancel _ _
  refine ⟨P,Z,l,Real.by_bit ?_⟩
  intro k
  rcases total i k with a|a
  · obtain ⟨n,rfl⟩ := apart a
    have t := (extract_bit P Z i j n).trans (u n)
    rw [l] at t
    exact bx_inj (bit_bool _ _) (bit_bool _ _) t
  have s := share_initial g P Z k a
  rw [l] at s
  exact s.symm.trans (h _ a)

end Inverse
