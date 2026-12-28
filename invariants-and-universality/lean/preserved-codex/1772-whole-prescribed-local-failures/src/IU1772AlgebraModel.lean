import IU1772AlgebraKeys
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Invariant (U R X : ZFSet.{u}) :=
  ∀ r ∈ R, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ U, pair (pair x y) z ∈ r → z ∈ X

def Model (U R X Y : ZFSet.{u}) := X ⊆ Y ∧ Invariant U R Y

section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d : α → ZFSet.{u}}
variable (W : Space N)
include W
def invariantTest (hu : Slot ctx a) (hr : Slot ctx b) (hx : Slot ctx c) :
    Test ctx (fun v => Invariant (a v) (b v) (c v)) :=
  Test.every W hr (Test.every W hx.up (Test.every W hx.up.up (Test.every W hu.up.up.up
    ((doubleEdge W Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up).imp
      (Test.mem Slot.new hx.up.up.up.up)))))

def modelTest (hu : Slot ctx a) (hr : Slot ctx b) (hx : Slot ctx c) (hy : Slot ctx d) :
    Test ctx (fun v => Model (a v) (b v) (c v) (d v)) :=
  (subTest W hx hy).and (invariantTest W hu hr hy)
end

theorem small_model (W : Space N) (idx : Indexed N n) (um : U ∈ N) (rm : R ∈ N)
    (ops : ∀ r ∈ R, Single r) (xm : X ∈ N) (xu : X ⊆ U)
    (sq : Below N (prod n n) n) (a : Below N X n) (b : Below N R n)
    (dn : D ∈ n) (jn : j ∈ n) (ne : D ≠ j) :
    ∃ Y ∈ N, Y ⊆ U ∧ Model U R X Y ∧ Below N Y n := by
  have nm := idx.1
  obtain ⟨F,fm,K,km,f,k,sep⟩ := keys W nm xm rm sq a b dn jn ne
  obtain ⟨Z,zm,_,step,one⟩ := safety (U := U) W nm um rm fm km f k sep ops
  have v := two nm zm
  obtain ⟨Y,ym,h⟩ := select W um v (Test.someIn W (parameter v 0)
    (Test.edge W Slot.new input.up (parameter v 1).up))
  refine ⟨Y,ym,fun _ e => ((h _).mp e).1,⟨?_,?_⟩,?_⟩
  · intro x l
    obtain ⟨i,c,_⟩ := f.1.2 _ l
    have p := (pair_mem_prod.mp (f.1.1 c)).2
    exact (h _).mpr ⟨xu l,i,p,step _ p _ (xu l) (.inl c)⟩
  · intro r rr x l y p z zu q
    obtain ⟨u,i,d,w⟩ := (h _).mp l
    obtain ⟨u',j,m,s⟩ := (h _).mp p
    obtain ⟨l',g,_⟩ := k.1.2 _ (pair_mem_prod.mpr ⟨rr,pair_mem_prod.mpr ⟨d,m⟩⟩)
    have ln := (pair_mem_prod.mp (k.1.1 g)).2
    exact (h _).mpr ⟨zu,l',ln,step _ ln _ zu
      (.inr ⟨r,rr,i,d,j,m,g,x,u,y,u',w,s,q⟩)⟩
  let V := pairSep (fun x i => pair i x ∈ Z) Y n
  have vm : V ∈ N := relation W ym nm v _
    (Test.edge W Slot.new Slot.new.up (parameter v 1).up.up)
  refine thin_relation W ym idx vm ?_
    (fun _ _ _ g k => one _ _ _ (rel_pair.mp g).2.2 (rel_pair.mp k).2.2)
  intro x l
  obtain ⟨i,p,k⟩ := ((h _).mp l).2
  exact ⟨_,p,rel_pair.mpr ⟨l,p,k⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
