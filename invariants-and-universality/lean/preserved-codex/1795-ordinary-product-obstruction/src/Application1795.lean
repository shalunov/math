import Iteration1795

/-! On any compatible input, one label pins down the test. With the
test fixed, each letter reads precisely the indicated stream coordinate. -/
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
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

theorem atSlotIff (c : Frame V m) {Z l t : S.{u}} (hi : argSlot ∈ Z)
    (fn : SetFunction Z K arg) (ha : token ∈ K) (hl : l ∈ K)
    (edge : pairSet argSlot l ∈ arg) (ht : t ∈ C.streams) (lab : C.label token t l) :
    H.atSlot C host key seq token arg argSlot time value ↔
      ∃ b ∈ K, pairSet time b ∈ t ∧ H.represents C host seq value key b := by
  constructor
  · rintro ⟨l',hl',g,t',ht',w,b,hb,e,p⟩
    have eq := (fn.2 _ hi).2 _ hl' _ hl g edge
    have u : C.label token t' l := by
      obtain ⟨r,hr,h,z⟩ := w
      exact ⟨r,hr,(PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp h,z⟩
    have et := (C.recoverLabel c ha ha ht' ht hl u lab).2
    exact ⟨_,hb,(PSet.Mem.congr_right et).mp e,p⟩
  exact fun a => ⟨_,hl,edge,_,ht,lab,a⟩

theorem fixedTest (c : Frame V m) {Z : S.{u}} (fn : SetFunction Z K arg)
    (hh : host ∈ V) (hg : arg ∈ V) (ht : time ∈ O) (z : Z ∈ V)
    (inside : ∀ i ∈ L, i ∈ Z) (ne : ∃ i, i ∈ L)
    (hj : key ∈ K) (hs : seq ∈ C.streams) (ha : token ∈ K)
    (match₁ : H.compatibleAt C L host key seq token arg) :
    H.read C L host arg time ↔
      ∃ u ∈ H.pool, H.word C host key seq token arg time L u ∧ H.accepts O K host key seq u := by
  refine ⟨?_,fun h => ⟨_,hj,_,hs,_,ha,match₁,h⟩⟩
  rintro ⟨j,hj',s,hs',a,ha',match₂,u,hu,w,k⟩
  obtain ⟨i,hi⟩ := ne
  obtain ⟨_,_,l,hl,il,t,ht₁,p,_⟩ := match₁.2.2 i hi time ht
  obtain ⟨_,_,l',hl',il',t',ht₂,p',_⟩ := match₂.2.2 i hi time ht
  have el := (fn.2 _ (inside i hi)).2 _ hl' _ hl il' il
  have l₂ : C.label a t' l := by
    obtain ⟨r,hr,h,y⟩ := p'
    exact ⟨r,hr,(PSet.Mem.congr_left (pairSet_congr el (.refl _))).mp h,y⟩
  have ea := (C.recoverLabel c ha' ha ht₂ ht₁ hl l₂ p).1
  have h₂ : C.label j s token := by
    obtain ⟨r,hr,h,y⟩ := match₂.2.1
    exact ⟨r,hr,(PSet.Mem.congr_left (pairSet_congr ea (.refl _))).mp h,y⟩
  obtain ⟨ej,es⟩ := C.recoverLabel c hj' hj hs' hs ha h₂ match₁.2.1
  have dom := fun i hi => c.down z (inside i hi)
  have rw₁ : Relation c (fun b q => H.word C host j s b arg time L q) := fun b q =>
    H.wordD C dom (con c hh) (con c (c.down C.kappa hj')) (con c (c.down C.streamsIn hs'))
      b (con c hg) (con c (c.down C.omega ht)) q
  have rw₂ : Relation c (fun x y => H.word C host x y token arg time L u ∧
      H.accepts O K host x y u) := fun x y =>
    (H.wordD C dom (con c hh) x y (con c (c.down C.kappa ha)) (con c hg)
      (con c (c.down C.omega ht)) (con c (c.down H.poolIn hu))).and
        (H.acceptsD C (con c hh) x y (con c (c.down H.poolIn hu)))
  exact ⟨u,hu,(rw₂.congr (c.down C.kappa hj') (c.down C.streamsIn hs') ej es).mp
    ⟨(rw₁.congr (c.down C.kappa ha') (c.down H.poolIn hu) ea (.refl _)).mp w,k⟩⟩

end Hosts

end IU1795.Ordinary
end
