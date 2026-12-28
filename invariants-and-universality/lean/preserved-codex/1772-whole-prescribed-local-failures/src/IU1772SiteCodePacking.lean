import IU1772SiteCodeParameters
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {α : Type (u+1)} {ctx : Env M α} {a y : α → ZFSet.{u}}
variable {xs : α → List ZFSet.{u}}

def Pack (ctx : Env M α) (xs : α → List ZFSet.{u}) :=
  Subtype fun _ : Test ctx.more (fun w => w.1 ∈ xs w.2) => ∀ w, ctx.fit w → ∀ x ∈ xs w, x ∈ M

def nilPack (ctx : Env M α) : Pack ctx (fun _ => []) :=
  ⟨(Test.eq Slot.new Slot.new).not.iff_of (fun _ _ => by simp),fun _ _ _ h => (List.not_mem_nil h).elim⟩

def add (s : Slot ctx a) (p : Pack ctx xs) : Pack ctx (fun w => a w :: xs w) :=
  ⟨((Test.eq Slot.new s.up).or p.1).iff_of (fun _ _ => List.mem_cons.symm),
   fun w m x l => (List.mem_cons.mp l).elim (fun h => h.symm ▸ s.inside m) (p.2 w m x)⟩

def packTest (W : Space M) (p : Pack ctx xs) (h : Slot ctx y) :
    Test ctx (fun w => y w = bundle (xs w)) := by
  apply ((Test.mem Slot.new h.up).iff p.1).all.iff_of
  intro w m
  constructor
  · intro k
    apply ZFSet.ext
    intro x
    rw [bundled]
    exact ⟨fun g => (k _ (W.down (h.inside m) g)).mp g,fun g => (k _ (p.2 w m x g)).mpr g⟩
  intro eq x _
  exact (congrArg (fun u => x ∈ u) eq).to_iff.trans bundled

def contents (n t e P Q F R A U Z H T : ZFSet.{u}) :=
  bundle [n,t,e,P,Q,F,R,A,U,∅,Z,H,T]

section
variable {n t e P Q F R A U Z H T : α → ZFSet.{u}}
def contentsTest (W : Space M) (hn : Slot ctx n) (ht : Slot ctx t) (he : Slot ctx e)
    (hp : Slot ctx P) (hq : Slot ctx Q) (hf : Slot ctx F) (hr : Slot ctx R)
    (ha : Slot ctx A) (hu : Slot ctx U) (hz : Slot ctx Z) (hh : Slot ctx H)
    (hT : Slot ctx T) (hy : Slot ctx y) :
    Test ctx (fun w => y w = contents (n w) (t w) (e w) (P w) (Q w) (F w) (R w) (A w) (U w)
      (Z w) (H w) (T w)) := by
  refine assign (a := fun _ => (∅ : ZFSet.{u})) (fun _ h => empty_mem W (hn.inside h))
    (emptyTest W Slot.new) (p := fun w i => y w = bundle [n w,t w,e w,P w,Q w,F w,R w,A w,U w,i,
      Z w,H w,T w]) ?_
  exact packTest W (add hn.up (add ht.up (add he.up (add hp.up (add hq.up (add hf.up
    (add hr.up (add ha.up (add hu.up (add Slot.new (add hz.up (add hh.up (add hT.up
      (nilPack _)))))))))))))) hy.up
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
