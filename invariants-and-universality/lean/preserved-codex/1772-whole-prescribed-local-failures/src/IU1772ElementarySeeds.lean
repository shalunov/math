import IU1772ElementaryClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Adequate (N n U R X : ZFSet.{u}) :=
  R ∈ N ∧ (∀ r ∈ R, Single r) ∧ Below N R n ∧ X ∈ N ∧ X ⊆ U ∧ Below N X n ∧
  n ⊆ X ∧ ∀ Y, Y ⊆ U → Model U R X Y → ElementaryIn Y U

theorem include_params (W : Space N) (h : Arithmetic N n t) (um : U ∈ N)
    (xm : X ∈ N) (xu : X ⊆ U) (xb : Below N X n)
    {args : List ZFSet.{u}} (p : Hulls.Contains U args) :
    ∃ Y ∈ N, Y ⊆ U ∧ Below N Y n ∧ X ⊆ Y ∧ Hulls.Contains Y args := by
  obtain ⟨D,d,i,k⟩ := h.room
  have high : High n n := fun _ m => larger W (W.down h.idx.1 d) d k h.idx.1 h.reg m
  obtain ⟨O,om,o,os⟩ := digits W h.idx.1 h.reg.1.1 high d
  induction args with
  | nil => exact ⟨X,xm,xu,xb,fun _ l => l,fun _ l => by simp at l⟩
  | cons a l ih =>
    obtain ⟨Y,m,s,b,f,r⟩ := ih (fun _ k => p _ (.tail _ k))
    have q := p a (.head _)
    have u := Reach.bunch_step W om o h.idx os ⟨m,s,b⟩ (W.down um q) q
    refine ⟨_,u.1,u.2.1,u.2.2,fun _ t => mem_insert_of_mem _ (f t),?_⟩
    intro x k
    rcases List.mem_cons.mp k with rfl|v
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (r _ v)

theorem prepare (W : Space N) (h : Arithmetic N n t)
    (st : Stable N χ) (tc : t ∈ χ) (um : sectionH N χ ∈ N) (tables : Tables N (sectionH N χ))
    {args : List ZFSet.{u}} (p : Hulls.Contains (sectionH N χ) args) :
    ∃ R X, Adequate N n (sectionH N χ) R X ∧ Hulls.Contains X args := by
  obtain ⟨R,m,o,b,X,k,s,u,q,r⟩ := elementary_basis W h st tc um tables
  obtain ⟨Y,w,l,d,f,a⟩ := include_params W h um k s u p
  exact ⟨R,Y,⟨m,o,b,w,l,d,fun _ v => f (q v),fun _ t g => r _ t
    ⟨fun _ c => g.1 (f c),g.2⟩⟩,a⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end
