module
public import WeightedPhysicalOnBase15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Weighted15
open Return14
variable {n:ℕ} {F:Type} [Field F] [Algebra ℂ F]

def physicalCoordinates (Y:Set (Vec n)) (U:Rows n n) (w:Fin n→ℕ) :
    Option (Fin n)→Polynomial (CoordRing Y)
  | none=>Polynomial.X
  | some i=>Polynomial.X^(w i)*Polynomial.C (∑j,algebraMap ℂ _ ((U i j):ℂ)*variableAt Y j)

theorem specialize_physical (Y:Set (Vec n)) (U:Rows n n) (w:Fin n→ℕ) (y:Vec n) (hy:y∈Y) (t:ℂ) :
    (fun j=>specializeTotal Y y hy t (physicalCoordinates Y U w j))=deform t (weightedSample U w t y) := by
  have hc (b:CoordRing Y) : specializeTotal Y y hy t (Polynomial.C b)=atPoint Y y hy b := by simp [specializeTotal]
  have hx : specializeTotal Y y hy t Polynomial.X=t := by simp [specializeTotal]
  funext j
  cases j with
  | none => simp [specializeTotal,physicalCoordinates,deform]
  | some j =>
    change specializeTotal Y y hy t (Polynomial.X^(w j)*Polynomial.C _) = t^(w j)* _
    rw [map_mul,map_pow,hx,hc];congr 1
    simp only [map_sum,map_mul,AlgHom.commutes,atPoint_var,Algebra.algebraMap_self_apply,addMap,lin]

theorem physical_locus_places (V:Set (Point n)) (U:Rows n n) (w:Fin n→ℕ)
    (i:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]F) (inj:Function.Injective i) (t:ℂ) (z:Vec n) :
    let x:=physicalCoordinates (addClosure V) U w
    weightedLocus V U w t z ↔
      ∃ω:ScaledChart ℂ (i∘x)→ₐ[ℂ]ℂ,∀j,ω (chartGen (K:=ℂ) (i∘x) j)=deform t z j := by
  let Y:=addClosure V
  let x:=physicalCoordinates Y U w
  dsimp only
  rw [←physical_closure_places Y x i inj (deform t z)]
  constructor
  · intro h p hz
    apply h _ (poly_eval p)
    intro s hs v hv
    have memb:v.1∈Y:=fun _ _ e=>e v hv
    simpa only [x,specialize_physical] using hz v.1 memb s hs
  · intro h f hf vanish
    obtain ⟨p,e⟩:=as_polynomial hf
    rw [e]
    apply h
    intro y hy s hs
    rw [show x=physicalCoordinates Y U w from rfl,specialize_physical,←e]
    let a:=fun y:Vec n=>deform s (weightedSample U w s y)
    have hpoly (j:Option (Fin n)) : Poly (fun y=>a y j) := by
      cases j with
      | none=>exact Poly.c s
      | some j=>exact (Poly.c (s^(w j))).mul (Poly.finsum Finset.univ _
          (fun k=>(Poly.c ((U j k):ℂ)).mul (Poly.x k)))
    exact hy _ (hf.comp a hpoly) (vanish s hs)

theorem contact_onBase_of_places {V:Set (Point n)} (h:WeightedContact V)
    (i:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]F) (inj:Function.Injective i)
    (lift:let w:=fun j=>if j∈h.slow then h.a else h.b
          let x:=physicalCoordinates (addClosure V) h.U w
          ∀u∈h.O,∀ᶠ(t:ℝ) in 𝓝[>] (0:ℝ),
            ∃ω:ScaledChart ℂ (i∘x)→ₐ[ℂ]ℂ,∀j,
              ω (chartGen (K:=ℂ) (i∘x) j)=deform (t:ℂ) (h.s (t,u)) j) : h.onBase := by
  apply contact_onBase_of_closed
  intro u hu
  filter_upwards [lift u hu] with t ht
  exact (physical_locus_places V h.U _ i inj _ _).mpr ht

end EAC.ResultI.Weighted15
end
