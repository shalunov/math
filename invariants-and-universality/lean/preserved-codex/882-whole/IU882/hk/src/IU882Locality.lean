import IU882Transfer
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Direct
universe u
variable {M : Model.{u}}
open Machine
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → Real M} {i j k : Γ → N M}

def Agree (x y : Real M) (n : N M) := ∀ i, i < n → bit x i = bit y i
theorem dAgree (u : RV A a) (v : RV A b) (w : Num A i) :
    D A fun t => Agree (a t) (b t) (i t) := by
  apply D.allN
  have h := Num.norm (V.last A)
  exact (h.lt w.up).imp ((u.up.bit.call h).eq (v.up.bit.call h))
theorem Agree.short {x y : Real M} {m n} (h : Agree x y n) (l : m ≤ n) : Agree x y m :=
  fun _ k => h _ (tll k l)

/-- A finite use bound, uniform in all target execution certificates. -/
def Use (x : Real M) (p k : N M) (P : Real M → M.obj → Prop) :=
  ∃ n, ∀ y G, Agree x y n → Cert y p k G → P y G

variable {x : Real M} {p l : N M} {F : M.obj}
variable {P Q : Real M → M.obj → Prop}
theorem Use.map (a : Use x p l P) (f : ∀ y G, P y G → Q y G) : Use x p l Q := by
  obtain ⟨n,h⟩ := a
  exact ⟨n,fun y G t c => f _ _ (h y G t c)⟩
theorem Use.both (a : Use x p l P) (b : Use x p l Q) :
    Use x p l (fun y G => P y G ∧ Q y G) := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,e⟩ := b
  exact ⟨plus n m,fun y G t c =>
    ⟨h y G (t.short (leP _ _)) c,e y G (t.short (leQ _ _)) c⟩⟩

def Fixed (x : Real M) (p l : N M) (F : M.obj) (j : N M) :=
  ∀ t, Use x p l fun _ G => entry M F j t = entry M G j t

syntax "loc1" : tactic
macro_rules
  | `(tactic| loc1) => `(tactic| first
    | with_reducible apply D.allR | with_reducible apply dCert
    | with_reducible apply dAgree | with_reducible apply dGives
    | with_reducible apply dCylinder | fo882)
macro "locD" : tactic => `(tactic| repeat' loc1)

theorem smallUse {j : N M} (h : Fixed x p l F j) (t n : N M) :
    Use x p l fun _ G => ∀ i, i < n → entry M F j (cp t i) = entry M G j (cp t i) := by
  apply D.ind (r:=fun m => Use x p l fun _ G =>
    ∀ i, i < m → entry M F j (cp t i) = entry M G j (cp t i)) _ _ _ n
  · unfold Use entry; locD
  · exact ⟨0,fun _ _ _ _ i e => (lt0 i e).elim⟩
  · intro i ih
    apply (ih.both (h (cp t i))).map
    intro y G v k e
    rcases ltS.mp e with rfl|k
    · exact v.2
    · exact v.1 _ k

def counter (M : Model.{u}) (B : M.obj) (j k i m : N M) :=
  iter (entry M B j (lo i)) (fun a b => entry M B k (cp (lo i) (cp a b))) m

theorem tick (B : M.obj) (k i : N M) :
    Step (fun a b => entry M B k (cp (lo i) (cp a b))) := by
  intro Γ A a b u v
  unfold entry; fd

theorem loopUse {j k : N M} (h : Fixed x p l F j) (e : Fixed x p l F k) (i m : N M) :
    Use x p l fun _ G => counter M F j k i m = counter M G j k i m := by
  apply D.ind (r:=fun n => Use x p l fun _ G =>
    counter M F j k i n = counter M G j k i n) _ _ _ m
  · unfold Use counter entry; locD
  · apply (h (lo i)).map
    intro y G u
    rwa [counter,counter,iter_zero _ (tick F k i),iter_zero _ (tick G k i)]
  · intro n ih
    apply (ih.both (e (cp (lo i) (cp n (counter M F j k i n))))).map
    rintro y G ⟨t,u⟩
    unfold counter at *
    rw [iter_succ _ (tick F k i),iter_succ _ (tick G k i),← t]
    exact u

end IU882.Direct
