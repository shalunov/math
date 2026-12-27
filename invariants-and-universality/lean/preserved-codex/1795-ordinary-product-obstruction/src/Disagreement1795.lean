import ActualWord1795

/-! One table blocks the actual ordered products of every internal
face-by-time family of host elements. The test is evaluated by looking
up its incidence graph, with no decoder in the resulting mismatch. -/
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
variable {H : Hosts V} {C : ResultCode M V κ Rl}
  {host key' seq token e outer f : S.{u}} {n : ℕ} {p' : Fin n ≃ I}

def disagreement (H : Hosts V) (host token f F table : S.{u}) (X : I → Type u)
    (M : Hull.{u}) (p : Fin n ≃ I) (Rl : S.{u}) :=
  ∃ x : Tuple (Axes X M), ∃ y ∈ Rl, pairSet (key M (coord X (forget X x))) y ∈ table ∧
    ∃ k ∈ segment M ℵ₀, ∃ u ∈ H.pool, H.pt host u ∧
      H.actual host F k (slot X M x) (List.ofFn p) u ∧
      ¬(k ∈ y ↔ pairSet (pairSet host token) u ∈ f)

theorem Miss.productDisagreement [Fintype I]
    (b : H.Miss C (orderKeys M p') v J W table) (d : DomainsIn V θ v)
    (c : Frame V m) (ord : PresentedOrdinal (segment M κ) (Trace M (Color κ)))
    (hj : J ∈ V) (hh : host ∈ J) (g : H.Basis C host e) (o : H.Operations host e)
    (tests : H.testGraph C J f)
    (hb : key' ∈ segment M κ) (hs : seq ∈ C.streams) (ha : token ∈ segment M κ)
    (lab : C.label key' seq token)
    (use : H.useful (segment M ℵ₀) (segment M κ) host e outer key' seq)
    (data : H.pointData (segment M ℵ₀) host (axisSet M (TaggedFace X)) F) :
    H.disagreement host token f F table X M p' v.reals := by
  have hv := c.down hj hh
  obtain ⟨T,hT,funT,q⟩ := H.pointStreams C c ord hv g hb hs use.2.1 d.faces data
  obtain ⟨_,_,_,x,t,ht,y,hy,et,a,k,hk,fail⟩ := b.streamDisagreement d c hh ha hT funT
  have pick (time) (h : time ∈ segment M ℵ₀) (i) :
      ∃ z ∈ H.pool, H.pt host z ∧ pairSet (pairSet (slot X M x i) time) z ∈ F ∧
        H.atSlot C host key' seq token t (key M i) time z := by
    obtain ⟨l,hl,w,s,hs',u,r⟩ := a i
    obtain ⟨b,hb',g,z,hz,v,m⟩ := q _ (d.faceMem x i) _ hs' u time h
    exact ⟨z,hz,m.1,v,l,hl,w,s,hs',r,b,hb',g,m⟩
  obtain ⟨u,hu,pu,prod,word⟩ := H.actualWord C g o x p' (pick k hk)
  have ok : H.compatibleAt C (orderKeys M p') host key' seq token t := by
    refine ⟨use.2.1,lab,fun i hi l hl => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    obtain ⟨z,hz,_,_,e⟩ := pick l hl (p' j)
    exact ⟨_,hz,e⟩
  have ne : ∃ i, i ∈ orderKeys M p' := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨_,List.mem_ofFn.mpr ⟨p'.symm i,rfl⟩⟩
  have fn := (d.exact.arguments _ (c.down d.args ht)).mp ht
  have inside (i) (hi : i ∈ orderKeys M p') :=
    ((keyOrder p' d).2 i).mpr ⟨i,hi,PSet.Equiv.refl _⟩
  have r := H.readProduct C c fn inside g o use hv (c.down d.args ht)
    d.positions ne hk ha hb hs ok hu word
  have z := H.testLookup C c tests hj hh hb hs ha lab use.2.1 hu pu
  exact ⟨x,y,hy,et,k,hk,u,hu,pu,prod,fun agree => fail (agree.trans (z.trans r.symm))⟩

end Hosts

end IU1795.Ordinary
end
