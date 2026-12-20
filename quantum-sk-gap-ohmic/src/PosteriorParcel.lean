module
public import PosteriorTrack


/-! Bundles -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def pointRoute : Route := fun _ => Measure.dirac 0
theorem pointOK (g : Grid) : RouteOK g pointRoute := by
  refine ⟨fun _ => by unfold pointRoute; infer_instance,fun d => by simp [pointRoute,supportX],?_⟩
  intro f v _ _ _ t
  simpa only [pointRoute,integral_dirac] using t (tendsto_const_nhds (x:=(0:Track)))

structure Parcel (g : Grid) where
  route : Route
  ok : RouteOK g route
structure Roll where
  μ : Measure ℝ
  fin : IsFiniteMeasure μ
attribute [local instance] Roll.fin

variable {g : Grid}

theorem rollExt {A B : Roll} (e : A.μ = B.μ) : A = B := by
  cases A; cases B; congr

theorem parcelExt {A B : Parcel g} (e : ∀ d, A.route d = B.route d) : A = B := by
  cases A; cases B; congr; exact funext e

instance : Mul Roll := ⟨fun A B => ⟨A.μ ∗ B.μ,by unfold Measure.conv; infer_instance⟩⟩
instance : One Roll := ⟨⟨Measure.dirac 0,inferInstance⟩⟩
theorem rollMul (A B : Roll) : (A * B).μ = A.μ ∗ B.μ := rfl
theorem rollOne : (1 : Roll).μ = Measure.dirac 0 := rfl
instance : CommMonoid Roll where
  mul_comm A B := rollExt (Measure.conv_comm A.μ B.μ)
  mul_assoc A B C := rollExt (Measure.conv_assoc A.μ B.μ C.μ)
  one_mul A := rollExt (Measure.dirac_zero_conv A.μ)
  mul_one A := rollExt (Measure.conv_dirac_zero A.μ)

instance : Mul (Parcel g) := ⟨fun A B => ⟨followX A.route B.route,stableConv A.ok B.ok⟩⟩
instance : One (Parcel g) := ⟨⟨pointRoute,pointOK g⟩⟩
instance (A : Parcel g) (d : ℝ) : IsFiniteMeasure (A.route d) := A.ok.fin d
instance : CommMonoid (Parcel g) where
  mul_comm A B := parcelExt fun d => Measure.conv_comm (A.route d) (B.route d)
  mul_assoc A B C := parcelExt fun d => Measure.conv_assoc (A.route d) (B.route d) (C.route d)
  one_mul A := parcelExt fun d => Measure.dirac_zero_conv (A.route d)
  mul_one A := parcelExt fun d => Measure.conv_dirac_zero (A.route d)

def reachHom (d : ℝ) : Parcel g →* Roll where
  toFun A := ⟨reachX A.route d, by unfold reachX; infer_instance⟩
  map_one' := by apply rollExt; exact Measure.map_dirac (f:=Prod.snd) (0:Track)
  map_mul' A B := rollExt (reachConv A.ok B.ok d)

def portHom (d : ℝ) : Parcel g →* Roll where
  toFun A := ⟨centreX A.route d, by unfold centreX; infer_instance⟩
  map_one' := by apply rollExt; exact Measure.map_dirac (f:=Prod.fst) (0:Track)
  map_mul' A B := rollExt (centreConv A.ok B.ok d)

def packageX (g : Grid) {f : ℝ → ℝ} (a : Profile f) (b : Bool) : Parcel g :=
  ⟨rail f b,railOk g a b⟩

theorem sameLength {f : ℝ → ℝ} (a : Profile f) (b : Bool) (d : ℝ) :
    reachHom d (packageX g a b) = reachHom d (packageX g a true) := by
  apply rollExt
  exact (reachRail f b d).trans (reachRail f true d).symm

theorem packageLength {f : ℝ → ℝ} (a : Profile f) (d : ℝ) :
    (reachHom d (packageX g a true)).μ = extent f d := reachRail _ _ _

theorem packagePort {f : ℝ → ℝ} (a : Profile f) (d : ℝ) :
    (portHom d (packageX g a true)).μ = meshMu f d := centreRail _ _

end Marked
end
end

/-! Bags -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

structure Sizes (Γ : ℝ) (K : ℝ → ℝ) where
  a : 0 < Γ
  p : Profile K

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (h : Sizes Γ K)
def fastBag (b : Bool) := packageX g (free_profile (show 0 < 2*Γ from mul_pos zero_lt_two h.a)) b
def slowBag (b : Bool) := packageX g (free_profile h.a) b
def bathBag (b : Bool) := packageX g h.p b
def pairBag (b : Bool) := fastBag g h b * bathBag g h b
def chainBag (q : ℕ) := slowBag g h true * pairBag g h true ^ q
def reserveBag (d : ℕ) := slowBag g h false * pairBag g h false ^ d
def bridgeBag (t : ℕ) := bathBag g h true * slowBag g h true ^ 3 * pairBag g h true ^ t
def noiseBag (u t : ℕ) := reserveBag g h u * bridgeBag g h t
def fullBag (q : ℕ) := bathBag g h true * slowBag g h true ^ 4 * pairBag g h true ^ q

theorem noiseReach (d : ℝ) (u t : ℕ) :
    reachHom d (noiseBag g h u t) = reachHom d (fullBag g h (u+t)) := by
  unfold noiseBag reserveBag bridgeBag fullBag pairBag fastBag slowBag bathBag
  simp only [map_mul,map_pow, sameLength (g:=g) _ false, pow_add]
  rw [show (4:ℕ) = 3+1 by rfl,pow_succ _ 3]
  ac_rfl

theorem uniformWalk (d : ℝ) (q : ℕ) :
    (reachHom d (chainBag g h q)).μ + (reachHom d (fullBag g h q)).μ =
      walk (extent (free (2*Γ)) d) (extent K d) (extent (free Γ) d) q := by
  let E := reachHom d (fastBag g h true)
  let B := reachHom d (bathBag g h true)
  let S := reachHom d (slowBag g h true)
  rw [← packageLength (g:=g) (free_profile (mul_pos zero_lt_two h.a)) d,
    ← packageLength (g:=g) h.p d,← packageLength (g:=g) (free_profile h.a) d]
  change _ = walk E.μ B.μ S.μ q
  simp only [chainBag,fullBag,pairBag,map_mul,map_pow]
  change (S * (E*B)^q).μ + (B * S^4 * (E*B)^q).μ = _
  induction q with
  | zero =>
    rw [walk_zero,pow_zero,mul_one,mul_one,show B*S^4 = B*S*S*S*S by rw [show (4:ℕ) = 3+1 from rfl,pow_succ, pow_succ, pow_two]; simp only [mul_assoc]]
    simp only [rollMul]
  | succ q ih =>
    rw [walk_next,← ih,pow_succ,mul_comm E B,← mul_assoc,← mul_assoc (B*S^4)]
    have := E.fin
    have := B.fin
    have := (S * (B*E)^q).fin
    have := (B*S^4 * (B*E)^q).fin
    rw [Measure.add_conv,Measure.add_conv]
    simp only [← mul_assoc,rollMul]

theorem heldMass {f : ℝ → ℝ} (p : Profile f) {d : ℝ} (l : 0 < d) :
    (portHom d (packageX g p false)).μ = ENNReal.ofReal (bu f d) • Measure.dirac 0 := by
  rw [show (portHom d (packageX g p false)).μ = _ from holdRail f d,meshMu,if_pos l,
    discrete_mass p l]
  rfl

attribute [local instance] Roll.fin

theorem inactivePair {d : ℝ} (l : 0 < d) :
    (portHom d (pairBag g h false)).μ =
      ENNReal.ofReal (eu Γ d * bu K d) • Measure.dirac 0 := by
  have u : (portHom d (fastBag g h false)).μ = ENNReal.ofReal (eu Γ d) • Measure.dirac 0 := by
    rw [show (portHom d (fastBag g h false)).μ = _ from holdRail (free (2*Γ)) d,
      meshMu,if_pos l,free_discrete_total h.a l]
  rw [pairBag,map_mul,rollMul,u,Measure.conv_smul_left,Measure.dirac_zero_conv,
    bathBag,heldMass g h.p l,smul_smul,ENNReal.ofReal_mul (by unfold eu; have := h.a; positivity)]

end Marked
end
end

/-! Parcels -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (h : Sizes Γ K)
attribute [local instance] Roll.fin

theorem heldPower (A : Roll) {z : ℝ} (hz : 0 ≤ z)
    (h : A.μ = ENNReal.ofReal z • Measure.dirac 0) (n : ℕ) :
    (A^n).μ = ENNReal.ofReal (z^n) • Measure.dirac 0 := by
  induction n with
  | zero => simp [rollOne]
  | succ n ih =>
    rw [pow_succ,rollMul,ih,Measure.conv_smul_left,Measure.dirac_zero_conv,h,smul_smul,
      pow_succ,ENNReal.ofReal_mul (pow_nonneg hz _)]

theorem noisePort {d : ℝ} (l : 0 < d) (u t : ℕ) :
    (portHom d (noiseBag g h u t)).μ =
      ENNReal.ofReal (bu (free Γ) d * (eu Γ d * bu K d)^u) • (portHom d (bridgeBag g h t)).μ := by
  have v := h.a
  have e : 0 ≤ eu Γ d := by unfold eu; positivity
  have k : 0 ≤ bu K d := add_nonneg (integral_nonneg h.p.nn) (mul_nonneg l.le (h.p.nn _))
  have w : 0 ≤ bu (free Γ) d :=
    add_nonneg (integral_nonneg (free_profile v).nn) (mul_nonneg l.le ((free_profile v).nn _))
  rw [noiseBag,reserveBag,map_mul,map_mul,map_pow,rollMul,rollMul,slowBag,heldMass g _ l,
    Measure.conv_smul_left,Measure.dirac_zero_conv,heldPower _ (mul_nonneg e k) (inactivePair g h l),
    smul_smul,Measure.conv_smul_left,Measure.dirac_zero_conv,ENNReal.ofReal_mul w]

theorem bridgeCount (r v m : ℕ) :
    (fastBag g h true * bathBag g h true)^r *
      (slowBag g h true * ((bathBag g h true * fastBag g h true)^m * bathBag g h true) *
       slowBag g h true) * (slowBag g h true * (bathBag g h true * fastBag g h true)^v)
      = bridgeBag g h (r+v+m) := by
  unfold bridgeBag pairBag
  rw [mul_comm (bathBag g h true) (fastBag g h true),pow_add,pow_add,
    show (3:ℕ)=2+1 from rfl,pow_succ _ 2,pow_two]
  ac_rfl

theorem plainCount (r v : ℕ) :
    (fastBag g h true * bathBag g h true)^r *
      (slowBag g h true * (bathBag g h true * fastBag g h true)^v) = chainBag g h (r+v) := by
  unfold chainBag pairBag
  rw [mul_comm (bathBag g h true) (fastBag g h true),pow_add]
  ac_rfl

end Marked
end
end

/-! Controls -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

variable {g : Grid} {A B : Parcel g} {M N' : Sq n}

structure CoversX (M : Sq n) (A : Parcel g) : Prop where
  pos : nn M
  covers : ∀ i, posRow p.x M i ≤ (portHom p.δ A).μ

theorem coverProfile {f : ℝ → ℝ} (u : Profile f) :
    CoversX p (bathMatrix p.x p.δ f) (packageX g u true) := by
  refine ⟨fun _ _ => mul_nonneg p.b.le (u.nn _),fun i => ?_⟩
  rw [packagePort,meshMu,if_pos p.b]
  exact sampled u p.b p.mesh _

theorem coverOne : CoversX p (1 : Sq n) (1 : Parcel g) := by
  constructor
  · intro i j
    simp only [Matrix.one_apply]
    split <;> simp
  intro i
  rw [map_one,rollOne]
  apply atomic_order (fun _ _ e => regular_inj p.b p.mesh (sub_left_inj.mp e))
  intro j
  by_cases e : i = j
  · subst j; simp
  · simp [e]

theorem coverMul (a : CoversX p M A) (b : CoversX p N' B) :
    CoversX p (M*N') (A*B) := by
  have := (portHom p.δ B).fin
  constructor
  · exact mat_nonneg a.pos b.pos
  rw [map_mul,rollMul]
  exact compose_row (regular_inj p.b p.mesh) a.pos b.pos a.covers b.covers

theorem coverPow (a : CoversX p M A) (t : ℕ) :
    CoversX p (M^t) (A^t) := by
  induction t with
  | zero => rw [pow_zero,pow_zero]; exact coverOne p
  | succ t ih => rw [pow_succ,pow_succ]; exact coverMul p ih a

theorem coverAtom (a : CoversX p M A) (i j : SiteX n) :
    ENNReal.ofReal (M i j) ≤ (portHom p.δ A).μ {p.x j-p.x i} :=
  (scalar_atom (x:=fun k => p.x k-p.x i) (w:=M i) j).trans (a.covers i _)

variable (g : Grid) (h : Sizes p.Γ p.K)

theorem coverPlain (r v : ℕ) :
    CoversX p (prefixX p r * suffixX p v) (chainBag g h (r+v)) := by
  rw [← plainCount]
  exact coverMul p (coverPow p (coverMul p (coverProfile p _) (coverProfile p _)) _)
    (coverMul p (coverProfile p _) (coverPow p (coverMul p (coverProfile p _) (coverProfile p _)) _))

def relayed (r v m : ℕ) :=
  prefixX p r * (slowX p * envelope p.B p.E m * slowX p) * suffixX p v

theorem coverRelay (r v m : ℕ) :
    CoversX p (relayed p r v m) (bridgeBag g h (r+v+m)) := by
  rw [← bridgeCount]
  have e : CoversX p p.E (fastBag g h true) := coverProfile p _
  have b : CoversX p p.B (bathBag g h true) := coverProfile p _
  have s : CoversX p (slowX p) (slowBag g h true) := coverProfile p _
  exact coverMul p (coverMul p (coverPow p (coverMul p e b) _)
    (coverMul p (coverMul p s (coverMul p (coverPow p (coverMul p b e) _) b)) s))
    (coverMul p s (coverPow p (coverMul p b e) _))

end Marked
end
end

#print Marked.Parcel
#print Marked.Roll
#print Marked.Sizes
#print Marked.CoversX
#check Marked.pointOK
#print axioms Marked.pointOK
#check Marked.rollExt
#print axioms Marked.rollExt
#check Marked.parcelExt
#print axioms Marked.parcelExt
#check Marked.rollMul
#print axioms Marked.rollMul
#check Marked.rollOne
#print axioms Marked.rollOne
#check Marked.sameLength
#print axioms Marked.sameLength
#check Marked.packageLength
#print axioms Marked.packageLength
#check Marked.packagePort
#print axioms Marked.packagePort
#check Marked.noiseReach
#print axioms Marked.noiseReach
#check Marked.uniformWalk
#print axioms Marked.uniformWalk
#check Marked.heldMass
#print axioms Marked.heldMass
#check Marked.inactivePair
#print axioms Marked.inactivePair
#check Marked.heldPower
#print axioms Marked.heldPower
#check Marked.noisePort
#print axioms Marked.noisePort
#check Marked.bridgeCount
#print axioms Marked.bridgeCount
#check Marked.plainCount
#print axioms Marked.plainCount
#check Marked.coverProfile
#print axioms Marked.coverProfile
#check Marked.coverOne
#print axioms Marked.coverOne
#check Marked.coverMul
#print axioms Marked.coverMul
#check Marked.coverPow
#print axioms Marked.coverPow
#check Marked.coverAtom
#print axioms Marked.coverAtom
#check Marked.coverPlain
#print axioms Marked.coverPlain
#check Marked.coverRelay
#print axioms Marked.coverRelay
