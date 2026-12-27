import BlockRule1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {I Z r₀ T S₀ F₀ : S.{u}} {D₁ : DomainsOn V O Θ K}
  {k : ℕ} {l : Digit.{u} k → S.{u}}

theorem rulesOfBank (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (ht : Θ ∈ V)
    (b : TableBank H C N Θ J I Z r₀ bank) (idx : Cells D₁ I W) :
    ∃ L : Rules c W N, L.good = Bundle O Θ V bank := by
  choose deg ge hi t face w hw e using siteForm b idx
  refine ⟨⟨ho,down,idx.inside,deg,fun i => lt_of_lt_of_le (by decide : 0 < 2) (ge i),
    Bundle O Θ V bank,bundleD c ho ht b.inside,?_,?_,?_⟩,rfl⟩
  · intro i
    obtain ⟨s,f,sl,_,faces⟩ := slices c D₁ ho down (N.mem (deg i))
    have u := (faces _).mpr (face i)
    obtain ⟨d,hd,r⟩ := oneIn c idx.inside (repMem i)
    obtain ⟨g,hg,p⟩ := oneIn c sl.faces u
    obtain ⟨T,hT,et⟩ := (b.fn.2 _ (hi i)).1
    refine ⟨d,hd,⟨_,c.down b.candidates.tables hT,et,_,sl.sites,_,sl.faces,
      ⟨sl.site,fun _ _ => sl.face _⟩,_,hw i,g,hg,
      fun z hz => (PSet.Mem.congr_left ((p z).mp hz)).mpr u,
      .inl (fun x hx y hy => ((p x).mp hx).trans ((p y).mp hy).symm),
      fun z hz => ⟨_,(p _).mpr (.refl _),((r _).mp hz).trans (e i)⟩⟩,(r _).mpr (.refl _)⟩
  · rintro n d ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,cover⟩ i x
    obtain ⟨_,_,u⟩ := cover _ x
    exact (cellEq (u.symm.trans (e i))).1
  rintro n d ⟨T,hT,u,s,hs,f,hf,q,w,hw,t,ht,z,part,h⟩ a _ sub
  exact ⟨T,hT,u,s,hs,f,hf,q,w,hw,t,ht,z,part,fun x hx => h _ (sub _ hx)⟩

theorem degreeAt (L : Rules c W N) {z : Site W} {n : ℕ}
    (law : L.good = Bundle O Θ V bank) (e : (rep z).Equiv (cell (N.tick n) t w)) :
    L.deg z = n := by
  obtain ⟨d,_,h,b⟩ := L.single z
  rw [law] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,cover⟩ := h
  obtain ⟨_,_,u⟩ := cover _ b
  exact tickEq (cellEq (u.symm.trans e)).1

end IU1795.Ordinary.Fourth
end
