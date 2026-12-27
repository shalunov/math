import CanonicalInputs1795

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

def Mismatch (H : Hosts V) (N : Clock O) (Θ Rl S₀ F₀ h b test F T : S.{u}) (k : ℕ) :=
  ∃ x ∈ S₀, ∃ y ∈ Rl, pairSet x y ∈ T ∧ ∃ l, RowFaces V N k Θ F₀ x l ∧
    ∃ w ∈ O, ∃ z ∈ H.pool, H.pt h z ∧ H.actual h F w l (digits k) z ∧
      ¬(w ∈ y ↔ pairSet (pairSet h b) z ∈ test)

theorem canonicalMismatch (c : Frame V m) (mi : Minimum M V κ θ)
    (ht : segment M θ ∈ V) (hk : 2 ≤ k)
    (sl : Slice V (N₀.tick k) (segment M θ) S₀ F₀)
    (miss : Missed H code N₀ (N₀.tick k) (segment M θ) S₀ F₀ J T)
    (hj : J ∈ V) (hh : h ∈ J) (g : H.Basis code h e) (o : H.Operations h e)
    (tests : H.testGraph code J test) (hb : b ∈ segment M κ)
    (use : H.suitable code h e outer b)
    (data : H.pointData (segment M ℵ₀) h F₀ F) :
    Mismatch H N₀ (segment M θ) Rl S₀ F₀ h b test F T k := by
  obtain ⟨j,hj',s,hs,lab,suit,_⟩ := use
  have hv := c.down hj hh
  have down := ordinalDown mi.omega
  obtain ⟨streams,st,streamFn,values⟩ :=
    H.pointStreams code c mi.kappa hv g hj' hs suit.2.1 sl.faces data
  obtain ⟨labels,hl,fn,r⟩ := code.applyLabels c sl.faces hb st streamFn
  by_contra bad
  refine miss.2 ⟨_,hh,_,hl,fn,fun x hx => ?_⟩
  obtain ⟨l,faces⟩ := rowFaces c code.omega ht sl hx
  obtain ⟨a,ha,fa,linked,edges⟩ := rowLabels c code.omega code.kappa down faces fn
  obtain ⟨y,hy,ty⟩ := (miss.1.2 _ hx).1
  refine ⟨a,ha,fa,_,hy,ty,linked,(ordinalOutput c down (.refl (N₀.tick k)) hv ha fa).mpr ?_⟩
  have pick : Pick H code N₀ h j s b a F l := by
    intro w hw i
    obtain ⟨v,hv,u,t⟩ := edges i
    obtain ⟨stream,hs',edge,label⟩ := (r _ (faces i).1 _ hv).mp u
    obtain ⟨b,hb',p,z,hz,e,q⟩ := values _ (faces i).1 _ hs' edge w hw
    exact ⟨_,hz,q.1,e,_,hv,t,_,hs',label,_,hb',p,q⟩
  have ok : H.compatibleAt code (tickList N₀ k) h j s b a := by
    refine ⟨suit.2.1,lab,fun u hu w hw => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    obtain ⟨_,hz,_,_,slot⟩ := pick w hw ⟨i⟩
    exact ⟨_,hz,slot⟩
  have inside : ∀ i ∈ tickList N₀ k, i ∈ N₀.tick k := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact (N₀.lt _ _).mpr j.isLt
  have first : ∃ i, i ∈ tickList N₀ k := ⟨_,List.mem_ofFn.mpr ⟨⟨0,by omega⟩,rfl⟩⟩
  intro w hw
  obtain ⟨z,hz,pz,actual,word⟩ := canonicalWord g o pick hw
  have read := H.readProduct code c fa inside g o suit hv ha (c.down code.omega (N₀.mem _))
    first hw hb hj' hs ok hz word
  have app := H.testLookup code c tests hj hh hj' hs hb lab suit.2.1 hz pz
  have eq : w ∈ y ↔ pairSet (pairSet h b) z ∈ test := by
    by_contra q
    exact bad ⟨x,hx,y,hy,ty,l,faces,w,hw,z,hz,pz,actual,q⟩
  exact eq.trans (app.trans read.symm)

end IU1795.Ordinary.Transport
end
