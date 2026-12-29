import RR.ModelSimulated
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M}

def Measured (F : Real M → N M) : Prop :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {Y : Γ → Real M}, RV A Y → Num A (fun z => F (Y z))
def Window (n : N M) (F : Real M → N M) := ∀ x y, Agree x y n → F x = F y

def point (c : Coins m) (i : N M) := sample (look c.list i)
theorem pointD (c : Coins m) {I : Γ → N M} (i : Num A I) :
    RV A (fun z => point c (I z)) := sampleD ((Num.const _).look i)
theorem point_eq (c : Coins m) (x : Real M) :
    Agree (point c (Grid.digit c x)) x c.width :=
  (Grid.draw_design (Grid.digit_get c x).1 x).mp rfl
theorem point_id (c : Coins m) (h : i < m) : Grid.digit c (point c i) = i :=
  (Grid.draw_design h _).mpr (fun _ _ => rfl)

def mass (c : Coins m) (F : Real M → N M) := sigma m (fun i => F (point c i))
theorem measured_in (c : Coins m) (u : Measured F) :
    Inside (fun i => F (point c i)) :=
  graph_exists (u (pointD c (Num.norm (V.root M))))
theorem massD (c : Coins m) {f : Γ → Real M → N M}
    (t : Num A.up (fun z => f z.1 (point c (asN M z.2)))) :
    Num A (fun z => mass c (f z)) :=
  sigmaD (F:=fun z i => f z (point c i)) (Num.const _) t
theorem mass_plus (c : Coins m) (u : Measured F) (v : Measured H) :
    mass c (fun x => plus (F x) (H x)) = plus (mass c F) (mass c H) :=
  sigma_add (measured_in c u) (measured_in c v) _
theorem mass_mono (c : Coins m) (u : Measured F) (v : Measured H)
    (h : ∀ x, F x ≤ H x) : mass c F ≤ mass c H :=
  sigma_mono (measured_in c u) (measured_in c v) (fun _ _ => h _)

def tickets (c : Coins m) (F : Real M → N M) :=
  pile m (fun i j => j < F (point c i))

theorem ticket_card (c : Coins m) (u : Measured F) :
    Card (tickets c F) (mass c F) :=
  pile_card (fun i j => j.lt (u (pointD c i))) (measured_in c u)
    (fun _ _ => segment_card _)

theorem mass_reindex (c : Coins m) (u : Measured F) (v : Measured H)
    (d : Inside a) (w : ∀ i, i < m → a i < m)
    (t : ∀ i, i < m → a (a i) = i)
    (e : ∀ i, i < m → F (point c i) = H (point c (a i))) :
    mass c F ≤ mass c H := by
  let z := Num.norm (V.root M)
  have r : Inside (fun j => cp (a (lo j)) (hi j)) :=
    graph_exists (((FnV.fixed d).call z.lo).cp z.hi)
  apply (ticket_card c u).le (ticket_card c v) r
  · rintro _ ⟨i,j,h,l,rfl⟩
    rw [lo_cp,hi_cp]
    rw [e _ h] at l
    exact ⟨_,_,w _ h,l,rfl⟩
  rintro _ _ ⟨i,j,h,_,rfl⟩ ⟨k,l,g,_,rfl⟩ y
  simp only [lo_cp,hi_cp] at y
  obtain ⟨s,rfl⟩ := cp_inj y
  have f := congrArg a s
  rw [t _ h,t _ g] at f
  rw [f]

end Energy
end Shift
end Lottery
end Listing
end RR.Internal
