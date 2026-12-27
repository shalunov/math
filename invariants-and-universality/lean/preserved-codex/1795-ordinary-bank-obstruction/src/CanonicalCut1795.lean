import AxisColumns1795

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

variable {n i a b d t z₀ : S.{u}}

/-- A slice has no external function graphs. -/
structure Slice (V n Θ S₀ F₀ : S.{u}) : Prop where
  sites : S₀ ∈ V
  faces : F₀ ∈ V
  site : FullFunctions V n Θ S₀
  face : ∀ t, t ∈ F₀ ↔ FaceAt V Θ n t

theorem slices (c : Frame V m) (D₀ : DomainsOn V O Θ K) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hn : n ∈ O) :
    ∃ S₀ F₀, Slice V n Θ S₀ F₀ ∧ (∀ a, a ∈ S₀ ↔ pairSet n a ∈ D₀.sites) ∧
      ∀ a, a ∈ F₀ ↔ pairSet n a ∈ D₀.faces := by
  obtain ⟨s,hs,r⟩ := sectionIn c D₀.siteBox.graphsIn D₀.sitesIn D₀.siteRows (c.down ho hn)
  obtain ⟨f,hf,p⟩ := sectionIn c D₀.tagsIn D₀.facesIn D₀.faceRows (c.down ho hn)
  refine ⟨s,f,⟨hs,hf,?_,?_⟩,r,p⟩
  · intro a ha
    rw [r,D₀.site,and_iff_right hn,and_iff_right ha]
  intro t
  rw [p,memberPair D₀.faceRows,and_iff_right hn]
  refine ⟨And.right,fun u => ⟨?_,u⟩⟩
  obtain ⟨i,hi,b,hb,e,d,_,x,g⟩ := u
  exact (D₀.tagged _).mpr ⟨_,down _ hn _ hi,_,
    D₀.siteBox.contains (fun _ h => down _ hn _ (x.1 _ h).1) hb g,e⟩

def Cut (n Θ i a b : S.{u}) :=
  ∀ j ∈ n, ∀ t ∈ Θ, pairSet j t ∈ b ↔ ¬j.Equiv i ∧ pairSet j t ∈ a

def Deletion (V n Θ a i t : S.{u}) :=
  ∃ b ∈ V, t.Equiv (pairSet i b) ∧ Cut n Θ i a b

theorem cutD {w u : A → S.{u}} (hn : T c R x) (ht : T c R y)
    (hi : T c R z) (ha : T c R w) (hb : T c R u) :
    D c R (fun s => Cut (x s) (y s) (z s) (w s) (u s)) :=
  hn.all (ht.wk.all ((hb.wk.wk.edge (var c).wk (var c)).bi
    (((var c).wk.eq hi.wk.wk).neg.and (ha.wk.wk.edge (var c).wk (var c)))))

theorem deletionD {w u : A → S.{u}} (hn : T c R x) (ht : T c R y)
    (ha : T c R z) (hi : T c R w) (hf : T c R u) :
    D c R (fun s => Deletion V (x s) (y s) (z s) (w s) (u s)) :=
  ((hf.wk.eq (hi.wk.pair (var c))).and (cutD hn.wk ht.wk hi.wk ha.wk (var c))).existsV

theorem deletion (c : Frame V m) (hn : n ∈ V) (ht : Θ ∈ V) (ha : a ∈ V)
    (fn : SetFunction n Θ a) (hi : i ∈ n) :
    ∃ t, FaceAt V Θ n t ∧ Deletion V n Θ a i t := by
  obtain ⟨d,hd,q⟩ := deleteOne c hn hi
  have r : Relation c (fun j y => pairSet j y ∈ a) := fun j y => (con c ha).edge j y
  obtain ⟨b,hb,f,p⟩ := r.graph hd ht (fun j hj => fn.2 _ (q.1 j hj).1)
  refine ⟨pairSet i b,facePair.mpr ⟨hi,hb,d,hd,q,f⟩,b,hb,.refl _,?_⟩
  intro j hj y hy
  exact ⟨fun e => let u := (typed f e).1
                  ⟨(q.1 _ u).2,(p _ u _ hy).mp e⟩,
    fun e => (p _ (q.2 _ hj e.1) _ hy).mpr e.2⟩

theorem cutTyped (atFace : FaceAt V Θ n t) (e : t.Equiv (pairSet i b)) :
    ∀ z ∈ b, ∃ j ∈ n, ∃ y ∈ Θ, z.Equiv (pairSet j y) := by
  obtain ⟨_,_,_,_,eq,d,_,q,g⟩ := atFace
  obtain ⟨_,u⟩ := groundPair_inj (e.symm.trans eq)
  intro z hz
  obtain ⟨j,hj,y,hy,w⟩ := g.1 _ ((PSet.Mem.congr_right u).mp hz)
  exact ⟨j,(q.1 _ hj).1,y,hy,w⟩

end IU1795.Ordinary.Transport
end
