import IU873Compact
/-! Swapping the selected bits with a second independent finite word is
an injection in the model. There is no appeal to an ambient product theorem. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


structure Slots (M : Model.{u}) where
  f : Fn M
  g : Fn M
  hf : Inside f
  hg : Inside g
  back : ∀ i, g (f i) = i

namespace Slots
variable (s : Slots M) {y : Γ → Real M}

def sample (a : Real M) := tape fun j => bit a (s.f j)

def fill (n : N M) (a b : Real M) := tape fun t =>
  if s.f (s.g t) = t ∧ s.g t < n then bit b (s.g t) else bit a t

def take (n : N M) (a b : Real M) := tape fun j =>
  if s.f j < n then bit a (s.f j) else bit b j

theorem sampleV (v : RV A x) : RV A (fun z => s.sample (x z)) :=
  FnV.tape (t:=fun z j => bit (x z) (s.f j))
    (bitV v.up ((FnV.fixed s.hf).call (Num.norm (V.last _))))

theorem fillV (u : Num A i) (v : RV A x) (w : RV A y) :
    RV A (fun z => s.fill (i z) (x z) (y z)) := by
  let t := Num.norm (V.last A)
  let j := (FnV.fixed s.hg).call t
  exact FnV.tape (t:=fun z t => if s.f (s.g t) = t ∧ s.g t < i z then
      bit (y z) (s.g t) else bit (x z) t)
    (Num.cond ((((FnV.fixed s.hf).call j).eq t).and (j.lt u.up)) (bitV w.up j) (bitV v.up t))

theorem takeV (u : Num A i) (v : RV A x) (w : RV A y) :
    RV A (fun z => s.take (i z) (x z) (y z)) := by
  let j := Num.norm (V.last A)
  let t := (FnV.fixed s.hf).call j
  exact FnV.tape (t:=fun z j => if s.f j < i z then bit (x z) (s.f j) else bit (y z) j)
    (Num.cond (t.lt u.up) (bitV v.up t) (bitV w.up j))

theorem sample_bit (a : Real M) (j : N M) : bit (s.sample a) j = bit a (s.f j) := by
  have h : Inside (fun t => bit a (s.f t)) :=
    graph_exists (bitV (RV.const _) ((FnV.fixed s.hf).call (Num.norm (V.root M))))
  rw [sample,h.bit_tape,bit_bool]

theorem fill_bit (n : N M) (a b : Real M) (t : N M) :
    bit (s.fill n a b) t =
      if s.f (s.g t) = t ∧ s.g t < n then bit b (s.g t) else bit a t := by
  let j := Num.norm (V.root M)
  let v := (FnV.fixed s.hg).call j
  have h : Inside (fun t => if s.f (s.g t) = t ∧ s.g t < n then bit b (s.g t) else bit a t) :=
    graph_exists (Num.cond ((((FnV.fixed s.hf).call v).eq j).and (v.lt (Num.const n)))
      (bitV (RV.const _) v) (bitV (RV.const _) j))
  rw [fill,h.bit_tape]
  split <;> exact bit_bool _ _

theorem take_bit (n : N M) (a b : Real M) (j : N M) :
    bit (s.take n a b) j = if s.f j < n then bit a (s.f j) else bit b j := by
  let u := Num.norm (V.root M)
  let t := (FnV.fixed s.hf).call u
  have h : Inside (fun j => if s.f j < n then bit a (s.f j) else bit b j) :=
    graph_exists (Num.cond (t.lt (Num.const n)) (bitV (RV.const _) t) (bitV (RV.const _) u))
  rw [take,h.bit_tape]
  split <;> exact bit_bool _ _

theorem swap_inj {a b c d : Real M} {n : N M}
    (l : Agree (s.fill n a b) (s.fill n c d) n)
    (r : Agree (s.take n a b) (s.take n c d) n) : Agree a c n ∧ Agree b d n := by
  constructor
  · intro t h
    by_cases e : s.f (s.g t) = t ∧ s.g t < n
    · have q := r (s.g t) e.2
      simpa only [take_bit,e.1,ite_eq_left h] using q
    simpa only [fill_bit,ite_eq_right e] using l t h
  · intro j h
    by_cases e : s.f j < n
    · simpa only [fill_bit,s.back,h,and_self,ite_true] using l (s.f j) e
    simpa only [take_bit,ite_eq_right e] using r j h

theorem fill_local {a b c d : Real M} {n : N M} (p : Agree a c n) (q : Agree b d n) :
    Agree (s.fill n a b) (s.fill n c d) n := by
  intro j t
  rw [fill_bit,fill_bit]
  split
  next h => exact q _ h.2
  exact p _ t

end Slots

theorem cost_map {P Q : Real M → Prop} {f g : Real M → Real M → Real M} {n : N M}
    (p : Region M P) (q : Region M Q)
    (df : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}, RV A x → RV A y →
      RV A (fun t => f (x t) (y t)))
    (dg : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}, RV A x → RV A y →
      RV A (fun t => g (x t) (y t)))
    (l : Local n P) (map : ∀ a b, P a → Q (f a b))
    (inj : ∀ a b c d, Agree (f a b) (f c d) n → Agree (g a b) (g c d) n →
      Agree a c n ∧ Agree b d n) :
    size P n ≤ size Q n := by
  let r (u : N M) := cp (Cyl (f (unword (lo u)) (unword (hi u))) n)
    (Cyl (g (unword (lo u)) (unword (hi u))) n)
  let u := Num.norm (V.root M)
  let x := unwordD u.lo
  let y := unwordD u.hi
  have h : Inside r := graph_exists ((cylD (df x y) (Num.const n)).cp
    (cylD (dg x y) (Num.const n)))
  apply cancel_stretch (n:=n)
  apply (copy_count (slice_local p n) (size_card p n) n).le
    (copy_count (slice_local q n) (size_card q n) n) h
  · rintro _ ⟨_,v,rfl,⟨a,rfl,t⟩,_⟩
    simp only [r,lo_cp,hi_cp]
    exact ⟨_,_,rfl,⟨_,rfl,map _ _ (l _ _ (agreeCyl (unword_cyl _)) t)⟩,_,rfl⟩
  rintro _ _ ⟨_,v,rfl,⟨a,rfl,_⟩,hv⟩ ⟨_,w,rfl,⟨c,rfl,_⟩,hw⟩ e
  simp only [r,lo_cp,hi_cp] at e
  have t := cp_inj e
  have b := inj _ _ _ _ (cyl_same.mp t.1) (cyl_same.mp t.2)
  have eq {i j : N M} (u : Level n i) (v : Level n j) (e : Agree (unword i) (unword j) n) :
      i = j := seg_unword_inj u v (seg_iff.mpr e)
  rw [eq ⟨a,rfl⟩ ⟨c,rfl⟩ b.1,eq hv hw b.2]

end IU873
