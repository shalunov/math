import Solution.TheoremTwo

/-! The two time bounds are polynomials with nonnegative integer coefficients.
The variables are encoded length, ground size and number of observations. -/
namespace Cube.Fit.Bounded

inductive Poly3 : (ℕ → ℕ → ℕ → ℕ) → Prop
  | enc : Poly3 (fun b _ _ => b)
  | size : Poly3 (fun _ n _ => n)
  | count : Poly3 (fun _ _ m => m)
  | lit (c : ℕ) : Poly3 (fun _ _ _ => c)
  | add {f g} : Poly3 f → Poly3 g → Poly3 (fun b n m => f b n m + g b n m)
  | mul {f g} : Poly3 f → Poly3 g → Poly3 (fun b n m => f b n m * g b n m)
  | pow {f} (e : ℕ) : Poly3 f → Poly3 (fun b n m => f b n m ^ e)

theorem Poly3.mono {f} (h : Poly3 f) {b B n N m M : ℕ} (hb : b ≤ B)
    (hn : n ≤ N) (hm : m ≤ M) : f b n m ≤ f B N M := by
  induction h with
  | enc => exact hb
  | size => exact hn
  | count => exact hm
  | lit => exact le_rfl
  | add _ _ i j => exact Nat.add_le_add i j
  | mul _ _ i j => exact Nat.mul_le_mul i j
  | pow e _ i => exact Nat.pow_le_pow_left i e

/- The certificate is evaluated in the semiring of polynomial expressions
with their closure proofs attached. Both equalities below are definitional. -/
namespace Certificate
structure P where
  value : ℕ → ℕ → ℕ → ℕ
  proof : Poly3 value
instance (c : ℕ) : OfNat P c := ⟨⟨_,Poly3.lit c⟩⟩
instance : Add P := ⟨fun x y => ⟨_, Poly3.add x.proof y.proof⟩⟩
instance : Mul P := ⟨fun x y => ⟨_, Poly3.mul x.proof y.proof⟩⟩
instance : Pow P ℕ := ⟨fun x e => ⟨_, Poly3.pow e x.proof⟩⟩
def b : P := ⟨_,Poly3.enc⟩
def n : P := ⟨_,Poly3.size⟩
def m : P := ⟨_,Poly3.count⟩
def calls := 40000*(2*m*(78*157*n*m)^2)+1
def H := 10+m*(11+m)
def data := n+2*(H+10)+2
def debt := calls*(4*data+m+40)
def query := let u := m*(debt+1)+(data+m+16)+1
             let c := debt+u+1
             c+data+1+m*(c+1)+1
def D := 2*m*n+m^3
def R := 1+m*(2+n+m)+m^3*n
def L := 1000*(n+1)
def K := L*(1+D*(2+n+m^3*(1000*n)^2)^2)
def N := D*K^2+1
def matrix :=
  32*(1+n+m+n*m+m*m+D)+32*(1+m*(2+n+m)+m^3*(n+1))+
  R*(D+1)*(64*(1+n+m*(1+m*(1+m))))+32*(1+n*m+n*m*(m+1))
def solve := N * ((4*D+12)*R+3+(12*D+2))
def score := 3+2*m*(6+4*n)
def tests := m*(m*(n+1)+1)
def sep :=
  let setup := 2+n*(2+m*(10+8)+11)+m*(n+1)*(4+n*5)
  m*(setup+(n*(2*score+4)+3*n))+tests*(3+m*(7+n*4)+3)+(1+n*(4+2*m))
def stageCost := matrix+solve+sep+(48+2*n+m*(48+4*n))
def front := 1+5*n+m*(7*m^2+44*m+46)+(m+m*m+m*m)+m*(n+6*m+m*(4*n)+m*(4*n)+m*(9*H+75))
def time := front + m*(calls*stageCost)+m*calls

def width :=
  let a := n+2*query+10+m*(m*(m*(4*query+5)+1)+1)
  let u := N*(a+K+2)
  query+(u+(a+L+2)+(a+K+2)+(a+u+2)+D*(a+u+2)+2*query+L+8)
def cutWidth :=
  let c := width+width+1
  let u := m*(width+1)
  let op := 2+width+c+(2+width+1+u+1)+m*(c+1)+(u+u+1)
  (2*op+1+n+m+n+m+tests)+(2*((c+1)*score)+1)
def step := query+debt+4*data+2*m+calls+80
def pred := m*calls*((b+step+1)+1)+(7+data+1)+1
def register :=
  b+n+m+1000+time+(2*b+m+20+H*(H+1)+H)+pred+step+width+cutWidth+K+N
def bits := time*(64*(2*register+2)^3)
end Certificate

theorem polyCalls : Poly3 (fun _ n m => callsMax n m) := Certificate.calls.proof
theorem polyTime : Poly3 (fun _ n m => timeMax n m) := Certificate.time.proof
theorem polyBit : Poly3 Rational.bitMax := Certificate.bits.proof
/-- Only n and total encoded length occur on the right. -/
theorem bit_time_length {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    {vs : List V} (nv : vs.Nodup) (s : Rational.Sample V m) :
    Rational.bitWork (Rational.sampleBits s) vs s ≤
    Rational.bitMax (Rational.sampleBits s) (Fintype.card V) (Rational.sampleBits s) :=
  (Rational.encoded_time nv s).2.2.trans
    (polyBit.mono le_rfl le_rfl (Rational.length_le s))

end Cube.Fit.Bounded
