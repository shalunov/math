import CanonicalMismatch1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}
variable {N₀ : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {e outer Z i test : S.{u}}
open IU1795.Ordinary.Images
variable {g d : Weight.Raw.{u}} {j : ℕ}
  {D₁ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

theorem widenBlock {w z : S.{u}} {l : Digit.{u} k → S.{u}}
    (localRead : ∀ t ∈ F₀, ∀ i ∈ O, ∀ y, pairSet (pairSet t i) y ∈ f ↔ pairSet (cell n t i) y ∈ W₀)
    (faces : ∀ i, l i ∈ F₀) (hw : w ∈ O) (L : List (Digit.{u} k))
    (s : block g f w l L z) : block g W₀ w (fun i => pairSet n (l i)) L z := by
  induction L generalizing z with
  | nil => exact s
  | cons i L ih =>
    obtain ⟨x,h,y,p,mul⟩ := s
    exact ⟨_,(localRead _ (faces i) _ hw x).mp h,_,ih p,mul⟩

/-- A failed numerical inequality in a single supplied global assignment. -/
def WrongCut (V : S.{u}) (N : Clock O) (Θ Rl S₀ F₀ T W₀ ν : S.{u})
    (g : Weight.Raw.{u}) (j k : ℕ) :=
  ∃ x ∈ S₀, ∃ y ∈ Rl, pairSet x y ∈ T ∧ ∃ l, RowFaces V N k Θ F₀ x l ∧
    ∃ w ∈ O, ∃ z ∈ g.X,
      block g W₀ w (fun i => pairSet (N.tick k) (l i)) (digits k) z ∧
        ∃ t, pairSet z t ∈ ν ∧
          ((w ∈ y ∧ rad N 1 j ∉ t) ∨ (w ∉ y ∧ rad N 1 0 ∈ t))

theorem wrongCut (c : Frame V m) (mi : Minimum M V κ θ) (ht : segment M θ ∈ V)
    (hk : 2 ≤ k) (hi : N₀.tick k ∈ A₀)
    (sl : Slice V (N₀.tick k) (segment M θ) S₀ F₀)
    (miss : Missed H code N₀ (N₀.tick k) (segment M θ) S₀ F₀ J T)
    (idx : Cells D₁ A₀ W) (hj : J ∈ V) (hh : h ∈ J)
    (norm : Normalized code J L Y H)
    (entry : Normalize.Entry V (segment M κ) L Y h (d.indexed (segment M κ) β))
    (tests : H.testGraph code J test) (s : AdditiveGuest V g) (q : Hom V g d E)
    (wt : Gauge V g δ Z ν) (win : Window code H N₀ d h test E ν Z i b j)
    (basis : Assignment V W W₀ g) :
    WrongCut V N₀ (segment M θ) Rl S₀ F₀ T W₀ ν g j k := by
  obtain ⟨r,basic,op⟩ := norm.hosts _ hh _ entry
  obtain ⟨P,A,vec,map⟩ := splitVectors c code.omega (ordinalDown mi.omega) (N₀.mem k)
    hi idx sl s.sound.carrier basis
  obtain ⟨F,img⟩ := pointImages c s q entry.laws r vec
  obtain ⟨x,hx,y,hy,ty,l,faces,w,hw,u,_,_,actual,ne⟩ := canonicalMismatch c mi ht hk sl
    miss hj hh basic op tests win.token win.suitable img.data
  have mem (i) := (faces i).1
  obtain ⟨z,hz,sum⟩ := blockTotal s vec hw mem (digits k)
  have edge := (readBlock s q entry.laws r vec img sum u).mp actual
  obtain ⟨t,_,value⟩ := (wt.graph.1.2 z hz).1
  refine ⟨x,hx,y,hy,ty,l,faces,w,hw,z,hz,widenBlock map mem hw _ sum,t,value,?_⟩
  by_contra bad
  exact ne (win.bit wt edge value
    (fun marked => of_not_not (fun v => bad (.inl ⟨marked,v⟩)))
    (fun unmarked v => bad (.inr ⟨unmarked,v⟩)))

end IU1795.Ordinary.Transport
end
