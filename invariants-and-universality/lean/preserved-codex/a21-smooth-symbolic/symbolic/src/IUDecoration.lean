import IUTreeRules

/-! Exact spacer insertion for the horizontal twist. In (3.4) we use q minus
the reduced residue, so the two spacer lengths always add to q. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Symbolic
namespace Decoration

abbrev Letter := Fin (2^12) ⊕ Bool
def beginMark : Letter := Sum.inr false
def endMark : Letter := Sum.inr true

def j (a : Angle) (m : ℕ) := (((a.p : ZMod a.q)⁻¹ * (m : ZMod a.q))).val

theorem j_spec (a : Angle) (m : ℕ) :
    j a m < a.q ∧ a.p * j a m ≡ m [MOD a.q] := by
  let _ : NeZero a.q := ⟨a.pos.ne'⟩
  refine ⟨ZMod.val_lt _,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul,j,ZMod.natCast_zmod_val,← mul_assoc,
      ZMod.coe_mul_inv_eq_one a.p a.reduced,one_mul]

def residue (n : ℕ) (a : Angle) (m d : ℕ) :=
  (j a (Twist.offset n a.q d) + j a m) % a.q

theorem residue_spec (n : ℕ) (a : Angle) (m d : ℕ) :
    a.p * residue n a m d ≡ Twist.offset n a.q d + m [MOD a.q] := by
  unfold residue
  have hz := (j_spec a (Twist.offset n a.q d)).2.add (j_spec a m).2
  rw [← mul_add] at hz
  exact ((Nat.mod_modEq _ _).mul_left a.p).trans hz

def cat {α : Type} {N : ℕ} (f : Fin N → List α) := (List.ofFn f).flatten
def repeatWord {α : Type} (n : ℕ) (w : List α) := (List.replicate n w).flatten

variable {α : Type}
theorem cat_length {N q : ℕ} {f : Fin N → List α} (h : ∀ i, (f i).length = q) :
    (cat f).length = N*q := by
  induction N with
  | zero => simp [cat]
  | succ N ih =>
    have ht := ih (f := fun i => f i.succ) (fun i => h i.succ)
    unfold cat at ht ⊢
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ht,Nat.succ_mul,add_comm]

theorem cat_inj {N q : ℕ} {f g : Fin N → List α}
    (hf : ∀ i, (f i).length = q) (hg : ∀ i, (g i).length = q)
    (he : cat f = cat g) : ∀ i, f i = g i := by
  induction N with
  | zero => exact fun i => Fin.elim0 i
  | succ N ih =>
    unfold cat at he
    rw [List.ofFn_succ,List.ofFn_succ (f := g),List.flatten_cons,List.flatten_cons] at he
    have h := (hf 0).trans (hg 0).symm
    exact Fin.cases (List.append_inj_left he h)
      (ih (f := fun i => f i.succ) (g := fun i => g i.succ)
        (fun i => hf i.succ) (fun i => hg i.succ) (List.append_inj_right he h))

theorem repeat_length (n : ℕ) (w : List α) : (repeatWord n w).length = n*w.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    unfold repeatWord at *
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,add_comm]

theorem repeat_inj {n : ℕ} (hn : 0 < n) {u v : List α} (hl : u.length = v.length)
    (he : repeatWord n u = repeatWord n v) : u = v := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold repeatWord at he
  rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons] at he
  exact List.append_inj_left he hl

def block (n : ℕ) (a : Angle) (l m d : ℕ) (w : List Letter) : List Letter :=
  List.replicate (a.q - residue n a m d) beginMark ++
    (repeatWord (l-1) w ++ List.replicate (residue n a m d) endMark)

theorem block_length (n : ℕ) (a : Angle) {l : ℕ} (hl : 2 ≤ l) (m d : ℕ)
    {w : List Letter} (hw : w.length = a.q) :
    (block n a l m d w).length = l*a.q := by
  have hr : residue n a m d < a.q := Nat.mod_lt _ a.pos
  have h : (l-1)*a.q+a.q = l*a.q := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rw [block,List.length_append,List.length_append,List.length_replicate,List.length_replicate,
    repeat_length,hw]
  omega

theorem block_inj {n : ℕ} {a : Angle} {l m d : ℕ} (hl : 2 ≤ l)
    {u v : List Letter} (hv : u.length = v.length)
    (he : block n a l m d u = block n a l m d v) : u = v := by
  unfold block at he
  have h := List.append_inj_right he rfl
  apply repeat_inj (n := l-1) (by omega) hv
  exact List.append_inj_left h (by rw [repeat_length,repeat_length,hv])

variable {n c l : ℕ} {a : Angle}

def twist (n : ℕ) (a : Angle) (c l : ℕ)
    (w : Fin (Twist.blocks n a.q*c) → List Letter) :=
  cat fun m : Fin a.q => cat fun d : Fin (Twist.blocks n a.q) =>
    cat fun i : Fin c => block n a l m.val d.val (w (finProdFinEquiv (d,i)))

theorem twist_length {w : Fin (Twist.blocks n a.q*c) → List Letter}
    (hl : 2 ≤ l) (hw : ∀ i, (w i).length = a.q) :
    (twist n a c l w).length = Twist.blocks n a.q*c*l*a.q*a.q := by
  unfold twist
  have h := cat_length (f := fun m : Fin a.q => cat fun d : Fin (Twist.blocks n a.q) =>
    cat fun i : Fin c => block n a l m.val d.val (w (finProdFinEquiv (d,i))))
    (fun _ => cat_length fun _ => cat_length fun _ => block_length n a hl _ _ (hw _))
  exact h.trans (by ring)

theorem twist_inj {w v : Fin (Twist.blocks n a.q*c) → List Letter}
    (hl : 2 ≤ l) (hw : ∀ i, (w i).length = a.q) (hv : ∀ i, (v i).length = a.q)
    (he : twist n a c l w = twist n a c l v) : w = v := by
  unfold twist at he
  have hm := cat_inj (fun _ => cat_length fun _ => cat_length fun _ =>
    block_length n a hl _ _ (hw _)) (fun _ => cat_length fun _ => cat_length fun _ =>
    block_length n a hl _ _ (hv _)) he ⟨0,a.pos⟩
  funext z
  obtain ⟨⟨d,i⟩,rfl⟩ := finProdFinEquiv.surjective z
  have hd := cat_inj (fun _ => cat_length fun _ => block_length n a hl _ _ (hw _))
    (fun _ => cat_length fun _ => block_length n a hl _ _ (hv _)) hm d
  have hi := cat_inj (fun _ => block_length n a hl _ _ (hw _))
    (fun _ => block_length n a hl _ _ (hv _)) hd i
  exact block_inj hl ((hw _).trans (hv _).symm) hi

end Decoration
end ToralAbC.Symbolic
