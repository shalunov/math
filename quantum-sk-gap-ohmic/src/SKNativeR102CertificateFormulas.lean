module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace SKCold.R102Threshold

/-! Exact real source formulas from R102, chapter 6, lines 665–715.
Every denominator uses the original powers of r=√M and both tests
use the same a,b,c, as in the pinned source. -/

def g : ℝ := (150069:ℝ)/100000
def G : ℝ := g^2
def r (M : ℝ) : ℝ := Real.sqrt M
def A : ℝ := 4*G
def B : ℝ := 512*G/(15*Real.pi)
def C0 : ℝ := 32*G
def U : ℝ := (128*G^2+192*G)*8/(15*Real.pi)+768*G/(35*Real.pi)

def kLower (M : ℝ) : ℝ := A/(r M)^2+C0/(r M)^4-B/(r M)^3-2
def kUpper (M : ℝ) : ℝ := A/(r M)^2+128*G/(15*Real.pi*(r M)^3)-2
def LUpper (M : ℝ) : ℝ :=
  16*G/(r M)^2+(U+2*A*B)/(r M)^3-(B^2+2*A*C0)/(r M)^4+
    2*B*C0/(r M)^5-C0^2/(r M)^6-(r M)^2

def a (M : ℝ) : ℝ := Real.sqrt (LUpper M/kLower M)
def b (M : ℝ) : ℝ := Real.sqrt (2*M)
def c (M : ℝ) : ℝ := Real.sqrt ((2+kUpper M)*M)
def d (M : ℝ) : ℝ := a M+c M

def B0 (M : ℝ) : ℝ :=
  Real.pi*kLower M*M^2/(2*(a M+b M)*(b M+c M)*(a M+c M))
def B2 (M : ℝ) : ℝ := B0 M*(a M*b M+a M*c M+b M*c M)
def J0 (M : ℝ) : ℝ :=
  Real.pi/(32*(c M)^5*(d M)^2)+Real.pi/(16*(c M)^4*(d M)^3)+
    Real.pi/(16*(c M)^3*(d M)^4)
def J2 (M : ℝ) : ℝ := Real.pi/(32*(c M)^3*(d M)^2)+Real.pi*a M/(16*(c M)^2*(d M)^4)

def I0 (M : ℝ) : ℝ := B0 M+3*kLower M*M^4*J0 M
def I2 (M : ℝ) : ℝ := B2 M+3*kLower M*M^4*J2 M
def D0 (M : ℝ) : ℝ := 4*r M/3-Real.pi
def D2 (M : ℝ) : ℝ := 4*Real.pi*G-32*(r M)^3/15

end SKCold.R102Threshold
end
