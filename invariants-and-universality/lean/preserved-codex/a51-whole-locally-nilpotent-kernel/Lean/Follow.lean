module

public import Motion

/-!
Horizontal words in a patch. Shortening in the finite patch controls
the total number of letters. The witness of a horizontal step need
not agree with its witness of short ambient displacement.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
  {d s t n h e b k : ℕ} {m : Scheme G d} {ν : Scheme G h}
  {f : Vec h → Vec d} {S D : Set G} {U : Set X} {x y o : X}
  {r : Table d} {g : X → Vec d} {A R : Width d}

theorem Guide.word (p : Test S) (u : AtMost U n) (c : Chain (Guide S D) U x y) :
    Step (S^((D.ncard+2)*n)) x y := by
  rw [pow_mul]
  have b : Small (S^(D.ncard+2)) U n := fun _ => u.sub (fun _ a => Reach.right a)
  exact b.step (p.pow _) (chain_reach (c.mono Subset.rfl (fun _ _ _ _ e => e.2)))

theorem Scheme.patchRate (m : Scheme G d) (X : Type*) [MulAction G X] :
    ∃ a : ℕ, ∀ {s t A R}, Window s t A R → ∀ o : X,
      AtMost (Patch (rect m R) o) (t^a) ∧ (rect m A).ncard ≤ t^a := by
  obtain ⟨l,_,b⟩ := m.rectRate
  refine ⟨l*2,?_⟩
  intro s t A R v o
  have f := rectTest m R
  have lim := (b _ v.top R v.high).2
  constructor
  · have p := Ordered.countStep (f.pow 2).fin o
    exact ⟨p.1,p.2.trans (by
      rw [pow_mul,sq,sq]
      exact (ncard_mul_le f.fin f.fin).trans (Nat.mul_le_mul lim lim))⟩
  exact (ncard_le_ncard (rectMono m v.wide) f.fin).trans
    (lim.trans (power_up v.top (by omega)))

theorem liftLength (m : Scheme G d) (ν : Scheme G h) (X : Type*) [MulAction G X]
    (p : Regular (axes h) f) (eq : ∀ z, m.eval (f z) = ν.eval z) :
    ∃ l : ℕ, 0 < l ∧ ∀ {s t A R}, Window s t A R →
      ∀ {S : Set G}, Test S → S ⊆ ball ν s →
      ∀ (o x y : X), Chain (Guide S (rect m A)) (Patch (rect m R) o) x y →
      ∃ z : Vec h, Size (t^l) (f z) ∧ m.eval (f z) • x = y := by
  obtain ⟨a,b⟩ := m.patchRate X
  obtain ⟨_,w⟩ := estimate ν
  obtain ⟨j,jp,q⟩ := w.prefixBound h
  obtain ⟨l,u⟩ := p.bound
  obtain ⟨i,g⟩ := (((Controlled.id.power a).add (.const 2)).mul (Controlled.id.power a))
  refine ⟨(i+1)*j*(l+1),Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) jp) (Nat.succ_pos _),?_⟩
  intro s t A R v S hs sb o x y c
  obtain ⟨u₀,u₁⟩ := b v o
  obtain ⟨z,hz,rfl⟩ := Guide.word hs u₀ c
  have st := self_power v.top (Nat.succ_pos i)
  have large := v.top.trans st
  have len : ((rect m A).ncard+2)*t^a ≤ t^(i+1) :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right u₁ 2)).trans
      ((g t v.top).trans (power_up v.top (Nat.le_succ _)))
  obtain ⟨z,a,rfl⟩ := liftWord (pow_subset_pow_left
    (sb.trans (ball_mono (v.le.trans st))) hz)
  have sz : Size ((t^(i+1))^j) z := fun k => q large len a k k.isLt
  have up := large.trans (self_power large jp)
  refine ⟨z,?_,by rw [eq]⟩
  rw [pow_mul,pow_mul]
  exact (u _ up _ sz).mono (power_up up (Nat.le_succ _))

theorem Scheme.follow (m : Scheme G d) (ν : Scheme G h) (X : Type*) [MulAction G X]
    (p : Regular (axes h) f) (eq : ∀ z, m.eval (f z) = ν.eval z) (e : ℕ) :
    ∃ l : ℕ, ∀ {s t A R}, Window s t A R →
      ∀ {S : Set G}, Test S → S ⊆ ball ν s →
      ∀ {o : X} {b k r g}, Comparison m o s b k r → Reps m o r A R t e g →
      ∀ x y, Chain (Guide S (rect m A)) (Patch (rect m R) o) x y →
      ∃ z : Vec h, Size (t^l) (trim m r (m.mult (f z) (g x))) ∧
        m.eval (trim m r (m.mult (f z) (g x))) • o = y := by
  obtain ⟨a,pa,u⟩ := liftLength m ν X p eq
  obtain ⟨j,w⟩ := estimate m
  obtain ⟨l,_,q⟩ := w.trimEarlier
  have r := Controlled.id.power (max a e)
  obtain ⟨k,d⟩ := ((r.add r).add (r.power j)).power l
  refine ⟨k,?_⟩
  intro s t A R v S hs sb o b k' r' g c pr x y h
  obtain ⟨z,tz,ez⟩ := u v hs sb o x y h
  have top := self_power v.top (pa.trans_le (le_max_left a e))
  have size := w.sizeMult (v.top.trans top) (tz.mono (power_up v.top (le_max_left _ e)))
    ((pr.size x h.left).mono (power_up v.top (le_max_right a _)))
  refine ⟨z,?_,by rw [trim_eq c.fixes,m.product,mul_smul,pr.val x h.left,ez]⟩
  have low : t ≤ t^(max a e)+t^(max a e)+(t^(max a e))^j := by omega
  exact ((q _ (v.top.trans low) r' (fun i => (c.short i).mono (v.le.trans low))
    c.starts _).1 size).mono (d t v.top)

end Weiss.Box
