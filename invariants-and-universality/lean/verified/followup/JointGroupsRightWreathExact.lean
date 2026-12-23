module
public import JointGroupsTablesTensorsGroupsExact

@[expose] public section
open scoped Classical commutatorElement
universe u v w z
namespace IU.Root.Ch17.JointGroups
noncomputable section

@[ext] structure RightWreath (A : Type u) (Q : Type v) where
  base : Q → A
  top : Q

namespace RightWreath
variable {A : Type u} {Q : Type v} [Group A] [Group Q]

instance : Group (RightWreath A Q) where
  one := ⟨1,1⟩
  mul x y := ⟨fun t => x.base t * y.base (t*x.top),x.top*y.top⟩
  inv x := ⟨fun t => (x.base (t*x.top⁻¹))⁻¹,x.top⁻¹⟩
  mul_assoc x y z := by
    ext t
    · change x.base t * y.base (t*x.top) * z.base (t*(x.top*y.top)) =
        x.base t * (y.base (t*x.top) * z.base ((t*x.top)*y.top))
      rw [mul_assoc t, mul_assoc (x.base t)]
    · exact mul_assoc _ _ _
  one_mul x := by
    ext t
    · change 1 * x.base (t*1) = x.base t
      rw [one_mul,mul_one]
    · exact one_mul _
  mul_one x := by
    ext t
    · exact mul_one _
    · exact mul_one _
  inv_mul_cancel x := by
    ext t
    · change (x.base (t*x.top⁻¹))⁻¹ * x.base (t*x.top⁻¹) = 1
      exact inv_mul_cancel _
    · exact inv_mul_cancel _

@[simp] theorem one_base (t : Q) : (1 : RightWreath A Q).base t = 1 := rfl
@[simp] theorem one_top : (1 : RightWreath A Q).top = 1 := rfl
@[simp] theorem mul_base (x y : RightWreath A Q) (t : Q) :
    (x*y).base t = x.base t * y.base (t*x.top) := rfl
@[simp] theorem mul_top (x y : RightWreath A Q) : (x*y).top = x.top*y.top := rfl
@[simp] theorem inv_base (x : RightWreath A Q) (t : Q) : x⁻¹.base t = (x.base (t*x.top⁻¹))⁻¹ := rfl
@[simp] theorem inv_top (x : RightWreath A Q) : x⁻¹.top = x.top⁻¹ := rfl

def project : RightWreath A Q →* Q := ⟨⟨RightWreath.top,rfl⟩,fun _ _ => rfl⟩

def intoTop : Q →* RightWreath A Q := ⟨⟨fun q => ⟨1,q⟩, rfl⟩, by
  intro x y
  ext t
  · exact (one_mul (1 : A)).symm
  · rfl⟩

theorem project_surjective : Function.Surjective (@project A Q _ _) :=
  fun q => ⟨intoTop q,rfl⟩

def intoBase : (Q → A) →* RightWreath A Q := ⟨⟨fun p => ⟨p,1⟩,rfl⟩,by
  intro p v
  ext t
  · change p t*v t = p t*v (t*1)
    rw [mul_one]
  · exact (one_mul (1 : Q)).symm⟩

theorem projectKer_classTwo (hA : ClassTwo A) : ClassTwo (@project A Q _ _).ker := by
  have hComm (p : (project (A:=A) (Q:=Q)).ker) : p.val.top = 1 := MonoidHom.mem_ker.mp p.property
  let hpoint (t : Q) : (project (A:=A) (Q:=Q)).ker →* A := ⟨⟨fun p => p.val.base t,rfl⟩,by
    intro p v
    change (p.val*v.val).base t = _
    rw [mul_base,hComm p,mul_one]⟩
  intro x y z
  apply Subtype.ext
  apply RightWreath.ext
  · funext t
    let e := hpoint t
    have h := (hA (e x) (e y) (e z)).eq
    change e (x * ⁅y,z⁆) = e (⁅y,z⁆ * x)
    simpa only [map_mul,map_commutatorElement] using h
  · exact (hComm (x * ⁅y,z⁆)).trans (hComm (⁅y,z⁆ * x)).symm

variable {G : Type w} [Group G]

def regularExtensionEmbedding (π : G →* Q) (s : Q → G)
    (hs : Function.RightInverse s π) : G →* RightWreath π.ker Q where
  toFun g := ⟨fun y => ⟨s y * g * (s (y*π g))⁻¹,by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul,map_mul,map_inv,hs,hs,mul_inv_cancel]⟩,π g⟩
  map_one' := by ext y <;> simp
  map_mul' a b := by
    ext y
    · change s y*(a*b)*(s (y*π (a*b)))⁻¹ =
        s y*a*(s (y*π a))⁻¹ * (s (y*π a)*b*(s ((y*π a)*π b))⁻¹)
      rw [map_mul,← mul_assoc y (π a)]
      simp [mul_assoc]
    · exact π.map_mul a b

theorem regularExtensionEmbedding_injective (π : G →* Q) (s : Q → G)
    (hs : Function.RightInverse s π) : Function.Injective (regularExtensionEmbedding π s hs) := by
  intro x y h
  have ht : π x = π y := congrArg RightWreath.top h
  have hb : s 1 * x * (s (1*π x))⁻¹ = s 1 * y * (s (1*π y))⁻¹ :=
    congrArg (fun z : RightWreath π.ker Q => (z.base 1).val) h
  rw [ht] at hb
  exact mul_left_cancel (mul_right_cancel hb)

variable {B : Type w} {R : Type z} [Group B] [Group R]

def extendValue (f : A →* B) (i : Q →* R) (p : Q → A) (r : R) : B :=
  if h : r ∈ Set.range i then f (p h.choose) else 1

theorem extendValue_at (f : A →* B) {i : Q →* R} (hi : Function.Injective i)
    (p : Q → A) (q : Q) : extendValue f i p (i q) = f (p q) := by
  have h : i q ∈ Set.range i := ⟨q,rfl⟩
  rw [extendValue,dite_eq_left h,hi h.choose_spec]

theorem extendValue_away (f : A →* B) (i : Q →* R) (p : Q → A) {r : R}
    (h : r ∉ Set.range i) : extendValue f i p r = 1 := dite_eq_right h

def relayEmbedding (f : A →* B) (i : Q →* R) (hi : Function.Injective i) :
    RightWreath A Q →* RightWreath B R where
  toFun x := ⟨extendValue f i x.base,i x.top⟩
  map_one' := by
    ext r
    · by_cases h : r ∈ Set.range i
      · obtain ⟨q,rfl⟩ := h
        change extendValue f i 1 (i q) = 1
        rw [extendValue_at f hi]
        exact f.map_one
      · exact extendValue_away f i _ h
    · exact i.map_one
  map_mul' x y := by
    ext r
    · by_cases h : r ∈ Set.range i
      · obtain ⟨q,rfl⟩ := h
        change extendValue f i (x*y).base (i q) =
          extendValue f i x.base (i q) * extendValue f i y.base (i q*i x.top)
        rw [← map_mul i q x.top,extendValue_at f hi,extendValue_at f hi,extendValue_at f hi,mul_base,map_mul]
      · have h' : r*i x.top ∉ Set.range i := by
          rintro ⟨q,hq⟩
          exact h ⟨q*x.top⁻¹,by rw [map_mul,map_inv,hq,mul_assoc,mul_inv_cancel,mul_one]⟩
        change extendValue f i (x*y).base r =
          extendValue f i x.base r * extendValue f i y.base (r*i x.top)
        rw [extendValue_away f i _ h,extendValue_away f i _ h,extendValue_away f i _ h',mul_one]
    · exact i.map_mul _ _

theorem relayEmbedding_injective {f : A →* B} (hf : Function.Injective f)
    {i : Q →* R} (hi : Function.Injective i) : Function.Injective (relayEmbedding f i hi) := by
  intro x y h
  apply RightWreath.ext
  · funext q
    have h' := congrArg (fun z : RightWreath B R => z.base (i q)) h
    change extendValue f i x.base (i q) = extendValue f i y.base (i q) at h'
    rw [extendValue_at f hi,extendValue_at f hi] at h'
    exact hf h'
  · exact hi (congrArg RightWreath.top h)

end RightWreath
#print axioms RightWreath.regularExtensionEmbedding_injective
#print axioms RightWreath.relayEmbedding_injective
end
end IU.Root.Ch17.JointGroups
