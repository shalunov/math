import ProductReading1795

/-! A fold mentioning only the supplied point relation and the original
group operations. It does not mention the decoder or the target. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {J F W table : S.{u}} {L : List S.{u}}

namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {host arg key' seq token time e : S.{u}} {n : ℕ}

def actual (host F time : S.{u}) (face : I → S.{u}) : List I → S.{u} → Prop
  | [], u => H.one host u
  | i :: is, u => ∃ x ∈ H.pool, H.pt host x ∧ pairSet (pairSet (face i) time) x ∈ F ∧
      ∃ y ∈ H.pool, actual host F time face is y ∧ H.mul host x y u

omit [Nontrivial I] in
theorem actualWord (g : H.Basis C host e) (o : H.Operations host e)
    (x : Tuple (Axes X M)) (p : Fin n ≃ I)
    (pick : ∀ i, ∃ y ∈ H.pool, H.pt host y ∧ pairSet (pairSet (slot X M x i) time) y ∈ F ∧
      H.atSlot C host key' seq token arg (key M i) time y) :
    ∃ u ∈ H.pool, H.pt host u ∧ H.actual host F time (slot X M x) (List.ofFn p) u ∧
      H.word C host key' seq token arg time (orderKeys M p) u := by
  have fold (l : List I) :
      ∃ u ∈ H.pool, H.pt host u ∧ H.actual host F time (slot X M x) l u ∧
        H.word C host key' seq token arg time (l.map (key M)) u := by
    induction l with
    | nil => exact ⟨e,g.unitIn,g.pt,g.one,g.one⟩
    | cons i is ih =>
      obtain ⟨a,ha,pa,w,q⟩ := pick i
      obtain ⟨b,hb,pb,t,r⟩ := ih
      obtain ⟨u,hu,pu,m⟩ := o.total a ha pa b hb pb
      exact ⟨u,hu,pu,⟨a,ha,pa,w,b,hb,t,m⟩,a,ha,q,b,hb,r,m⟩
  simpa only [List.map_ofFn,Function.comp_def,orderKeys] using fold (List.ofFn p)

end Hosts

end IU1795.Ordinary
end
