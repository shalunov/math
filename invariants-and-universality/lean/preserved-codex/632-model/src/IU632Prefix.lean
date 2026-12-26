import IU632Data
import IU823NoI

open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def Ag (x y : Real M) (n : N M) := ∀ i, i < n → bit x i = bit y i

def Cont (H : Real M → Real M) :=
  ∀ x n, ∃ m, ∀ y, Ag x y m → Ag (H x) (H y) n

def Acts (H : Real M → Real M) := ∃ G : M.obj, ∀ x : Real M, H x = view M (read M G x.v)

def Reduces (H : Real M → Real M) := ∀ x y, E0 (H x) (H y) ↔ E0 x y

def UniformTail (H : Real M → Real M) (n m u k : N M) :=
  ∀ x y : Real M, (∀ i, n ≤ i → i < m → bit x i = bool (look u i)) →
    (∀ i, n ≤ i → bit x i = bit y i) → ∀ j, k ≤ j → bit (H x) j = bit (H y) j

def TailRefine (H : Real M → Real M) := ∀ n : N M,
  ∃ m u k, n ≤ m ∧ UniformTail H n m u k

theorem Acts.rv {H : Real M → Real M} (h : Acts H)
    {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (hx : RV A x) :
    RV A (fun a => H (x a)) := by
  obtain ⟨G,hG⟩ := h
  simp only [hG]
  exact RV.view ((V.const _).rd hx.v)

end InvariantsUniversality.Chapter6.InternalJ
