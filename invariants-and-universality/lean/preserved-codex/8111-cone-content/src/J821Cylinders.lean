import J821Games
import IU823Codes
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {a b c : Real M} {w v n m : N M}

theorem Agree.mono (h : Agree a b n) (e : m ≤ n) : Agree a b m :=
  fun i l => h i (tll l e)

theorem InCyl.down (h : InCyl a v) (e : Pre w v) : InCyl a w := by
  intro i l
  rw [h _ (tll l e.1),e.2 i l]

theorem InCyl.transfer (h : InCyl a w) (e : Agree a b (lo w)) : InCyl b w :=
  fun i l => (e i l).symm.trans (h i l)

theorem InCyl.same (h : InCyl a w) (e : InCyl b w) : Agree a b (lo w) :=
  fun i l => (h i l).trans (e i l).symm

theorem own (a : Real M) (n : N M) : InCyl a (Cyl a n) := by
  intro i l
  rw [Cyl,lo_tab] at l
  rw [Cyl,look_tab (bitIn _) l,bit_bool]

theorem agreeCyl (h : InCyl b (Cyl a n)) : Agree a b n := by
  have t := (own a n).same h
  rwa [Cyl,lo_tab] at t

theorem realize (w : N M) : ∃ a, InCyl a w := by
  have e : Inside (fun i => look w i) := graph_exists (by fw)
  exact ⟨tape (fun i => look w i),fun i _ => e.bit_tape i⟩

theorem through (h : InCyl a w) (e : lo w < n) :
    InCyl a (put w (Cyl a n)) ∧ lo (put w (Cyl a n)) = n := by
  have l : lo (put w (Cyl a n)) = n := by rw [size_put,stop,Cyl,lo_tab,ite_eq_left e]
  refine ⟨fun i u => ?_,l⟩
  rw [look_put u]
  split
  · exact h i ‹_›
  · exact own _ _ i (by rwa [Cyl,lo_tab,← l])

theorem extensions (h : InCyl a w) (e : InCyl a v) (f : Fn M) :
    ∃ m b, InCyl b v ∧ InCyl b (put (put w m) (f m)) := by
  let k := S (plus (lo w) (lo v))
  let m := Cyl a k
  obtain ⟨d,l⟩ := through (n:=k) h (llt (leP _ _) (next _))
  obtain ⟨b,t⟩ := realize (put (put w m) (f m))
  have g := d.same (t.down (prePut _ _))
  rw [l] at g
  exact ⟨m,b,e.transfer (g.mono (ll (leQ _ _) (.inr (next _)))),t⟩

/-- A dense requirement over an arbitrary response table. The first
component is a history key, the second an already played word. -/
def trial (T : Fn M) (j m : N M) := put (put (hi j) m) (T (cp (lo j) m))
def guard (T : Fn M) (j : N M) (x : Real M) :=
  InCyl x (hi j) → ∃ m, InCyl x (trial T j m)
def cert (T : Fn M) (j v : N M) :=
  ∀ x : Real M, InCyl x v → guard T j x

variable {T : Fn M}
theorem trialD (h : Inside T) (a : Num A i) (b : Num A j) :
    Num A (fun t => trial T (i t) (j t)) :=
  (a.hi.put b).put ((FnV.fixed h).call (a.lo.cp b))

theorem bank (h : Inside T) :
    ∃ B : Real M, Dense B ∧ ∀ a, AllOpen B a → ∀ j, guard T j a := by
  have d : D (base M) (fun t => cert T (lo (asN M t)) (hi (asN M t))) := by
    unfold cert guard trial
    obtain ⟨_,rfl⟩ := h.repr
    jl
  obtain ⟨B,mk⟩ := mark_set (cert T) d
  refine ⟨B,fun j w => ?_,fun a ha j => ?_⟩
  · obtain ⟨a,hx⟩ := realize w
    by_cases he : InCyl a (hi j)
    · obtain ⟨i,b,y,k⟩ := extensions he hx (fun i => T (cp (lo j) i))
      exact ⟨b,y,trial T j i,(mk _ _).mpr (fun _ hy _ => ⟨i,hy⟩),k⟩
    · refine ⟨a,hx,Cyl a (lo (hi j)),(mk _ _).mpr ?_,own _ _⟩
      intro b hb bad
      exact (he (bad.transfer (fun i l => (agreeCyl hb i l).symm))).elim
  · obtain ⟨v,k,p⟩ := ha j
    exact (mk j v).mp k a p

def onII (s : Fn M) := fun z => lo (s z)
def onI (s : Fn M) := fun z =>
  let k := lo z
  let n := lo k
  let H := lo (hi k)
  let b := hi (hi k)
  s (cp (S n) (cp H (cp (s (cp n H)) (cp (hi z) b))))

theorem both_banks {s : Fn M} (hs : Inside s) :
    (∃ B : Real M, Dense B ∧ ∀ a, AllOpen B a → ∀ j, guard (onI s) j a) ∧
    (∃ B : Real M, Dense B ∧ ∀ a, AllOpen B a → ∀ j, guard (onII s) j a) := by
  obtain ⟨_,rfl⟩ := hs.repr
  constructor <;> apply bank <;> apply graph_exists
  · unfold onI; fd
  · unfold onII; fd

end IU821FO

