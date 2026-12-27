import Positive224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {a₀ b₀ c₀ : N M}

/-- Zero is a pending answer. Stability asks for a whole neighbourhood
    of prefixes, including extensions off the closed witness. -/
def Tracks (r : Real M) (g : Fn M) (i v : N M) :=
  (∀ n, g (cp (Cyl r n) i) = 0 ∨ g (cp (Cyl r n) i) = S v) ∧
  ∃ n, ∀ w, n ≤ lo w → Agree r (unword w) n → g (cp w i) = S v

def Sim (r : Real M) (g f : Fn M) := ∀ i, Tracks r g i (f i)

def Stable (r : Real M) (P : N M → Prop) :=
  ∃ n, ∀ w, n ≤ lo w → Agree r (unword w) n → P w

variable {P Q : N M → Prop}

theorem Stable.and (a : Stable r₀ P) (b : Stable r₀ Q) : Stable r₀ fun w => P w ∧ Q w := by
  obtain ⟨n,u⟩ := a
  obtain ⟨m,v⟩ := b
  exact ⟨plus n m,fun w l h =>
    ⟨u w (ll (leP _ _) l) (h.mono (leP _ _)),v w (ll (leQ _ _) l) (h.mono (leQ _ _))⟩⟩

theorem Stable.imp (a : Stable r₀ P) (f : ∀ w, P w → Q w) : Stable r₀ Q :=
  let ⟨n,u⟩ := a; ⟨n,fun w l h => f w (u w l h)⟩

theorem Tracks.st (a : Tracks r₀ g i a₀) :
    Stable r₀ fun w => g (cp w i) = S a₀ := a.2

theorem Tracks.eq (a : Tracks r₀ g i a₀) (e : g (cp (Cyl r₀ n) i) ≠ 0) :
    g (cp (Cyl r₀ n) i) = S a₀ := (a.1 n).resolve_left e

def tagged (g : Fn M) (i : N M) := S (g (hi i))

theorem tag_sim (r : Real M) (f : Fn M) : Sim r (tagged f) f := by
  intro i
  exact ⟨fun n => .inr (by simp only [tagged,hi_cp]),
    0,fun w _ _ => by simp only [tagged,hi_cp]⟩

def probe (y : Real M) (i : N M) :=
  let j := div2 (hi i)
  if hi j = 0 then S (bit y (lo j)) else
    if lo j < lo (lo i) then S (bool (look (lo i) (lo j))) else 0

theorem probe_comp (y : Real M) : Computes (bit y) (probe y) :=
  let d := (compDiv (bit y)).ap Computes.ident.right
  d.right.ifz ((Computes.self (bitIn y)).ap d.left).succ
    (d.left.iflt Computes.ident.left.left (Computes.ident.left.look d.left).bool.succ (Computes.kon _))

theorem probe_sim (r y : Real M) : Sim r (probe y) (bit (join y r)) := by
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · simp only [Tracks,probe,hi_cp,div_even,ite_true,lo_cp]
    unfold ev; rw [(join_spec y r j).1]
    exact ⟨fun _ => .inr rfl,0,fun _ _ _ => rfl⟩
  simp only [Tracks,probe,hi_cp,div_odd,ite_eq_right nz,lo_cp]
  unfold ev; rw [(join_spec y r j).2]
  constructor
  · intro n
    rw [Cyl,lo_tab]
    split
    next h => exact .inr (by rw [look_tab (bitIn _) h,bit_bool])
    exact .inl rfl
  exact ⟨S j,fun w u v => by rw [ite_eq_left (tll (next _) u),v j (next _),unword_cyl w j
    (tll (next _) u)]⟩

end Joined224
