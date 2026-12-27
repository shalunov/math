import O8111Open

/-! The two half-turns retain their actual strategy keys. The tag is used only in the common state space. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

def key (p : Plays M) (n : N M) := cp n (history p.1.val p.2.val n)
def left (p : Plays M) (n : N M) := cp 0 (key p n)
def right (p : Plays M) (n : N M) := cp 1 (cp (key p n) (p.1.val n))
def root (M : Model.{u}) := cp (0:N M) (cp 0 0)

theorem initial (p : Plays M) : left p 0 = root M := by
  rw [left,key,hist_zero p.1.2 p.2.2]; rfl

theorem key_iff (p q : Plays M) (n : N M) :
    key p n = key q n ↔ (plays M).near p q n := by
  rw [key,key,cp_iff,and_iff_right rfl,history_exact p.1.2 p.2.2 q.1.2 q.2.2]
  exact ⟨fun h => ⟨fun i l => (h i l).1,fun i l => (h i l).2⟩,
    fun h i l => ⟨h.1 i l,h.2 i l⟩⟩

theorem left_iff (p q : Plays M) (n m : N M) :
    left p n = left q m ↔ n = m ∧ (plays M).near p q n := by
  rw [left,left,cp_iff,and_iff_right rfl]
  constructor
  · intro h
    have e : n = m := (cp_inj h).1
    subst m
    exact ⟨rfl,(key_iff p q n).mp h⟩
  rintro ⟨rfl,b⟩
  exact (key_iff p q n).mpr b

theorem right_iff (p q : Plays M) (n m : N M) :
    right p n = right q m ↔
      (n = m ∧ (plays M).near p q n) ∧ p.1.val n = q.1.val m := by
  rw [← left_iff,left,left,cp_iff,and_iff_right rfl,right,right,cp_iff,and_iff_right rfl,cp_iff]

theorem distinct (p q : Plays M) (n m : N M) : left p n ≠ right q m :=
  fun h => nz (cp_inj h).1.symm

def advance (x d : N M) : N M :=
  if lo x = 0 then cp 1 (cp (hi x) d)
  else cp 0 (cp (S (lo (lo (hi x)))) (cp (hi (lo (hi x))) (cp (hi (hi x)) d)))

theorem advanceD (m : Num A i) (e : Num A j) :
    Num A (fun t => advance (i t) (j t)) :=
  Num.cond (m.lo.eq (Num.const 0)) ((Num.const 1).cp (m.hi.cp e))
    ((Num.const 0).cp (m.hi.lo.lo.s.cp (m.hi.lo.hi.cp (m.hi.hi.cp e))))

theorem play_first (p : Plays M) (n : N M) :
    advance (left p n) (p.1.val n) = right p n := by
  simp only [advance,left,right,lo_cp,hi_cp,ite_true]

theorem play_second (p : Plays M) (n : N M) :
    advance (right p n) (p.2.val n) = left p (S n) := by
  simp only [advance,right,left,key,lo_cp,hi_cp,ite_eq_right nz,hist_s p.1.2 p.2.2]

theorem leftD (v : V A a) (m : Num A i) :
    Num A (fun t => left (playAt M (a t)) (i t)) :=
  (Num.const 0).cp (m.cp (Num.history (FnV.rd (fstD v)) (FnV.rd (sndD v)) m))

theorem rightD (v : V A a) (m : Num A i) :
    Num A (fun t => right (playAt M (a t)) (i t)) :=
  let f := FnV.rd (fstD v)
  (Num.const 1).cp ((m.cp (Num.history f (FnV.rd (sndD v)) m)).cp (f.call m))

def Valid (x : N M) := ∃ (p : Plays M) (n : N M), x = left p n ∨ x = right p n

theorem validD (m : Num A i) : D A (fun t => Valid (i t)) := by
  let R := fun x : N M => ∃ z n, x = left (playAt M z) n ∨ x = right (playAt M z) n
  have d : D A (fun t => R (i t)) := by
    apply D.ex; apply D.exN
    let n := Num.norm (V.last A.up)
    let z := (V.last A).up
    exact (m.up.up.eq (leftD z n)).or (m.up.up.eq (rightD z n))
  apply d.congr
  intro t
  constructor
  · exact fun ⟨z,n,h⟩ => ⟨playAt M z,n,h⟩
  rintro ⟨p,n,h⟩
  exact ⟨(plays M).addr p,n,by rw [play_fix]; exact h⟩

theorem reset_move (s : IU8111.Seq M) (n d : N M) :
    ∃ t : IU8111.Seq M, Prefix s.val t.val n ∧ t.val n = d := by
  let f := fun i => if i = n then d else s.val i
  let m := Num.norm (V.root M)
  have u : Inside f := graph_exists (Num.cond (m.eq (Num.const n)) (Num.const d)
    ((FnV.fixed s.2).call m))
  exact ⟨⟨f,u⟩,fun i l => (ite_eq_right (ne_of_lt l)).symm,ite_eq_left rfl⟩

theorem all_moves (v : Valid x) (d : N M) : Valid (advance x d) := by
  obtain ⟨p,n,rfl|rfl⟩ := v
  · obtain ⟨s,h,e⟩ := reset_move p.1 n d
    let q : Plays M := (s,p.2)
    have f : left p n = left q n :=
      (left_iff _ _ _ _).mpr ⟨rfl,h,fun _ _ => rfl⟩
    exact ⟨q,n,.inr (by rw [f,← e]; exact play_first q n)⟩
  obtain ⟨s,h,e⟩ := reset_move p.2 n d
  let q : Plays M := (p.1,s)
  have f : right p n = right q n :=
    (right_iff _ _ _ _).mpr ⟨⟨rfl,fun _ _ => rfl,h⟩,rfl⟩
  exact ⟨q,S n,.inl (by rw [f,← e]; exact play_second q n)⟩

end Reach

end IU8111DC
