import MartinLR.Transfer.Steps
import MartinLR.Transfer.Tilt
import MartinLR.Transfer.Density

/-! Actual conditional density tables of a signed finite event. Rows
hold completion counts. Denominators are cleared by one common scale. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

variable {d p q h k i : N M}
def conditional (u v m : N M) (f : Fn M) (i : N M) :=
  f i*u + IU823FO.cut m (f i)*v

theorem restore (l : i ≤ m) : i+IU823FO.cut m i=m := by
  obtain ⟨w,rfl⟩ := apart l
  rw [cut_plus,plus_eq]

theorem average (s : p+q=n) (e : 2 ≤ d) (z : Tilt.Heights p q n d u v)
    (l : f i ≤ m) :
    m*(n*d) ≤ 2*conditional u v m f i ∧ 2*conditional u v m f i ≤ 3*(m*(n*d)) := by
  have b := Tilt.bounded s e z
  simp only [←Counting.mul_eq,Limit.mul_bridge] at b
  change n*d ≤ 2*u ∧ n*d ≤ 2*v ∧ 2*u ≤ 3*(n*d) ∧ 2*v ≤ 3*(n*d) at b
  obtain ⟨a,b,c,g⟩ := b
  have l' := restore l
  have r := sum_mono (mul_lle (f i) a) (mul_lle (IU823FO.cut m (f i)) b)
  have t := sum_mono (mul_lle (f i) c) (mul_lle (IU823FO.cut m (f i)) g)
  rw [plus_eq,plus_eq] at r t
  have calc1 (a b : N M) : a*(2*u)+b*(2*v)=2*(a*u+b*v) := by grind
  have calc2 (a b : N M) : a*(n*d)+b*(n*d)=(a+b)*(n*d) := by grind
  have calc3 (a b : N M) : a*(3*(n*d))+b*(3*(n*d))=3*((a+b)*(n*d)) := by grind
  rw [calc2,l',calc1] at r
  rw [calc3,l',calc1] at t
  exact ⟨r,t⟩

theorem conditionalD (u v m) (r : Inside f) : Inside (conditional u v m f) := by
  let a := (FnV.fixed r).call (Num.norm (V.root M))
  exact graph_exists ((timesD a (Num.const _)).add
    (timesD ((Num.const _).cut a) (Num.const _)))

def signed (s : p+q=n) (t : 0 < n) (e : 2 ≤ d) (z : Tilt.Heights p q n d u v)
    (r : Inside f) (m' : 0 < m) (b : ∀ i, i < pow h → f i ≤ m) : Steps M where
  depth := h
  w := conditional u v m f
  valid := conditionalD _ _ _ r
  pos i hi := by
    have a := (average s e z (b i hi)).1
    have q' := tll (mul_pos m' (mul_pos t (tll (ltS.mpr (zle _)) e))) a
    rcases zle (conditional u v m f i) with rfl'|l
    · rw [←rfl',←mul_eq,times_zero] at q'
      exact (lt0 _ q').elim
    exact l
  ratio i hi j hj := by
    apply dropL (show (0:N M)<2 from ltS.mpr (zle _))
    rw [show 2*(3*conditional u v m f j)=3*(2*conditional u v m f j) by grind]
    exact ll (average s e z (b _ hi)).2 (mul_lle _ (average s e z (b _ hj)).1)

theorem total_weight (r : Inside f) (b : ∀ i, i < pow h → f i ≤ m)
    (e : sigma (pow h) f=p) (s : p+q=pow h*m) (u v : N M) :
    sigma (pow h) (conditional u v m f) = p*u+q*v := by
  let g := fun i => IU823FO.cut m (f i)
  have a : Inside g := graph_exists ((Num.const _).cut ((FnV.fixed r).call (Num.norm (V.root M))))
  have w : sigma (pow h) g = q := by
    have l := sigma_eq (n:=pow h) (fnPlus r a) (inside_const m)
      (fun i hi => restore (b i hi))
    rw [sum_add r a,e,sum_const,←s] at l
    exact cancel l
  rw [←e,←w,←sum_rmul r,←sum_rmul a]
  exact sum_add (fnProd r (inside_const _)) (fnProd a (inside_const _)) _

end CDF
end MartinLR.Transfer

