import Application1795

/-! The actual set of classes and projection, with an internal smallness
witness in the direction used by SetAtMost. -/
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

theorem Frame.power (c : Frame V m) {a : S.{u}} (ha : a ∈ V) :
    ∃ p ∈ V, FullSubsets V a p := by
  obtain ⟨x,hx,ex⟩ := c.name ha
  obtain ⟨p,hp,h⟩ := (m.full_sets (value G x hx) (value G x hx)).1
  refine ⟨p,(PSet.Mem.congr_right c.same).mpr hp,fun y hy => ?_⟩
  rw [h _ ((PSet.Mem.congr_right c.same).mp hy),PSet.subset_iff,PSet.subset_iff]
  simp only [PSet.Mem.congr_right ex]

namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {host key seq : S.{u}}

def cell (O K host seq x y : S.{u}) :=
  ∀ z ∈ H.pool, z ∈ y ↔ H.pt host z ∧ H.close O K host seq x z

include C in
theorem cellD (hh : T c R h) (hs : T c R s) (hx : T c R x) (hy : T c R y) :
    D c R (fun w => H.cell O K (h w) (s w) (x w) (y w)) :=
  (con c H.poolIn).all (((var c).mem hy.wk).bi
    ((H.ptD hh.wk (var c)).and (H.closeD C hh.wk hs.wk hx.wk (var c))))

def Parallel (O K host seq : S.{u}) :=
  ∀ x ∈ H.pool, H.pt host x → ∀ y ∈ H.pool, H.pt host y →
    H.close O K host seq x y → ∀ z ∈ H.pool, H.pt host z →
      (H.close O K host seq x z ↔ H.close O K host seq y z)

structure Target (O K host seq source range π : S.{u}) : Prop where
  sourceIn : source ∈ V
  sourceEq : ∀ x, x ∈ source ↔ x ∈ H.pool ∧ H.pt host x
  rangeIn : range ∈ V
  classes : ∀ y ∈ range, y ⊆ H.pool ∧ ∃ x ∈ source, H.cell O K host seq x y
  bound : SetAtMost V range K
  mapIn : π ∈ V
  projection : Graph source range π (H.cell O K host seq)
  onto : ∀ y ∈ range, ∃ x ∈ source, pairSet x y ∈ π

theorem smallTarget (c : Frame V m) {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (ord : PresentedOrdinal K ι) (hh : host ∈ V) (hj : key ∈ K) (hs : seq ∈ C.streams)
    (ht : H.test O K host key seq)
    (cancel : ∀ e ∈ H.pool, H.one host e → ∀ z ∈ H.pool, H.pt host z → H.mul host e z e → z.Equiv e)
    (basis : ∀ x ∈ H.pool, H.pt host x → H.refines K host x)
    (par : H.Parallel O K host seq) :
    ∃ src tgt π, H.Target O K host seq src tgt π := by
  obtain ⟨src,hsrc,srcEq⟩ := separate c H.poolIn (H.pt host) (H.ptD (con c hh) (var c))
  obtain ⟨pow,hpow,pwr⟩ := c.power H.poolIn
  have seqIn := c.down C.streamsIn hs
  have d : Relation c (H.cell O K host seq) :=
    fun x y => H.cellD C (con c hh) (con c seqIn) x y
  obtain ⟨tgt,htgt,tgtEq⟩ := separate c hpow (fun y => ∃ x ∈ src, H.cell O K host seq x y)
    ((con c hsrc).some (d (var c) (var c).wk))
  have cls (y) (hy : y ∈ tgt) : y ⊆ H.pool ∧ ∃ x ∈ src, H.cell O K host seq x y := by
    obtain ⟨p,u⟩ := (tgtEq y).mp hy
    exact ⟨(pwr _ (c.down htgt hy)).mp p,u⟩
  have uniq (x) (hx : x ∈ src) (z) (hz : z ∈ src) (e : H.close O K host seq x z)
      (y) (hy : y ∈ tgt) (w) (hw : w ∈ tgt)
      (a : H.cell O K host seq x y) (b : H.cell O K host seq z w) : y.Equiv w := by
    obtain ⟨u,p⟩ := (srcEq _).mp hx
    obtain ⟨v,q⟩ := (srcEq _).mp hz
    apply PSet.Mem.ext
    intro i
    by_cases hi : i ∈ H.pool
    · rw [a _ hi,b _ hi]
      exact and_congr_right (par x u p z v q e i hi)
    exact iff_of_false (fun h => hi (PSet.subset_iff.mp (cls _ hy).1 h))
      (fun h => hi (PSet.subset_iff.mp (cls _ hw).1 h))
  let edge (l y : S.{u}) := ∃ x ∈ src, H.represents C host seq x key l ∧ H.cell O K host seq x y
  have e : Relation c edge := fun x y => (con c hsrc).some
    ((H.representsD C (con c hh) (con c seqIn) (var c)
      (con c (c.down C.kappa hj)) x.wk).and (d (var c) y.wk))
  obtain ⟨f,hf,_,ep⟩ := e.collect C.kappa htgt
  have bound : SetAtMost V tgt K := by
    refine ⟨f,hf,?_,?_⟩
    · intro l hl y hy w hw a b
      obtain ⟨x,hx,p,r⟩ := (ep _ hl _ hy).mp a
      obtain ⟨z,hz,q,s⟩ := (ep _ hl _ hw).mp b
      exact uniq x hx z hz (H.sameTarget C c ((srcEq _).mp hz).1 hj hl p q) y hy w hw r s
    · intro y hy
      obtain ⟨x,hx,u⟩ := (cls _ hy).2
      obtain ⟨i,j⟩ := (srcEq _).mp hx
      obtain ⟨l,hl,repr⟩ := H.representsExists C c ord hh hj hs ht cancel i j (basis x i j)
      exact ⟨l,hl,(ep _ hl _ hy).mpr ⟨x,hx,repr,u⟩⟩
  have maps : MapsTo src tgt (H.cell O K host seq) := by
    intro x hx
    have v := c.down hsrc hx
    obtain ⟨y,hy,g⟩ := separate c H.poolIn (fun z => H.pt host z ∧ H.close O K host seq x z)
      ((H.ptD (con c hh) (var c)).and
        (H.closeD C (con c hh) (con c seqIn) (con c v) (var c)))
    have p := (pwr _ hy).mpr (PSet.subset_iff.mpr fun _ u => ((g _).mp u).1)
    have a : H.cell O K host seq x y := fun _ i => (g _).trans (and_iff_right i)
    refine ⟨⟨y,(tgtEq y).mpr ⟨p,x,hx,a⟩,a⟩,fun z hz w hw b g => ?_⟩
    apply PSet.Mem.ext
    intro i
    by_cases hi : i ∈ H.pool
    · rw [b _ hi,g _ hi]
    exact iff_of_false (fun h => hi (PSet.subset_iff.mp (cls _ hz).1 h))
      (fun h => hi (PSet.subset_iff.mp (cls _ hw).1 h))
  obtain ⟨π,hπ,g⟩ := d.graph hsrc htgt maps
  refine ⟨src,tgt,π,hsrc,srcEq,htgt,cls,bound,hπ,g,fun y hy => ?_⟩
  obtain ⟨x,hx,u⟩ := (cls _ hy).2
  exact ⟨x,hx,(g.2 _ hx _ hy).mpr u⟩

end Hosts

end IU1795.Ordinary
end
