import IU823Sem
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

def pow2 (n : N M) := iter 1 (fun _ t => plus t t) n
def cost (l : N M → N M) (k m L : N M) :=
  iter 0 (fun i t => plus t
    (pow2 (plus k (iter L (fun _ x => pred x) (l i))))) m

def AE (P : Real M → Prop) : Prop :=
  ∀ k : N M, ∃ l b : N M → N M, Inside l ∧ Inside b ∧
    (∀ m L, (∀ i, i < m → l i ≤ L) → cost l k m L ≤ pow2 L) ∧
    ∀ r, ¬ P r → ∃ i, ∀ j, j < l i →
      bit r j = if b (cp i j) = 0 then 0 else 1

def DMap (f : Real M → M.obj) :=
  Field f ∧ ∀ x y, degree x = degree y → f x = f y

def FiniteSet (a : M.obj) : Prop :=
  ∃ n : N M, ∃ h, ∀ y, M.mem y a → ∃ i : N M,
    i < n ∧ M.atPair h i.v y ∧
    ∀ z, M.atPair h i.v z → z = y

def Fiber (f : Real M → M.obj) (b r y x : Real M) :=
  TLe b x ∧ f x = degree r ∧ degree (join x r) = degree y

def Printed (M : Model.{u}) :=
  AD M → ∀ f : Real M → M.obj, DMap f →
  (∀ x, ∃ y : Real M, f x = degree y) →
  (∀ A, (∃ b : Real M, ∀ x, TLe b x → M.mem (f x) A) ↔
    AE (fun r : Real M => M.mem (degree r) A)) →
  ∃ base : Real M, ∀ b, TLe base b →
    (∃ c, AE (fun r => ∀ y, TLe (join c r) y →
      ∃ x, Fiber f b r y x)) ∧
    ∀ c, ¬ ∃ h : Real M → M.obj, DMap h ∧ AE (fun r =>
      h r ≠ M.empty ∧ FiniteSet (h r) ∧
      ∀ z, M.mem z (h r) →
        ∃ x, z = degree x ∧ Fiber f b r (join c r) x)

end
end IU863
