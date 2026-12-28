import IU1772RosterSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Compare (M t e C : ZFSet.{u}) :=
  C ∈ M ∧ ∀ k ∈ e, ∃ X, Fits M t X ∧ ∃ v : El e → ZFSet.{u}, Encoded M v ∧
    (∀ i, v i ∈ X) ∧ ∀ i j : El e, pair k (pair i.val j.val) ∈ C ↔ v i = v j

def Scheme (M t e : ZFSet.{u}) (r : El e → El e → Prop) :=
  ∃ C R, Compare M t e C ∧ R ∈ M ∧ Thin.Bounded e R ∧
    ∀ z : El e, High z.val z.val → (∃ x, x ∈ z.val) → Cof M z.val t →
    Reflects e R z.val → ∃ k ∈ z.val, ∀ l ∈ z.val, k ∈ l →
      ∀ i : El e, i.val ∈ z.val → pair l (pair z.val i.val) ∈ C → r i z

theorem pairing (W : Space M) (em : e ∈ M) (xm : X ∈ M) (ym : Y ∈ M)
    {v w : El e → ZFSet.{u}} (a : Encoded M v) (b : Encoded M w)
    (x : ∀ i, v i ∈ X) (y : ∀ i, w i ∈ Y) :
    Encoded M (fun i => pair (v i) (w i)) := by
  obtain ⟨F,fm,p⟩ := a
  obtain ⟨G,gm,q⟩ := b
  have r := two fm gm
  let R := pairSep (fun i z => split M z fun u w => pair i u ∈ F ∧ pair i w ∈ G) e (prod X Y)
  have rm : R ∈ M := relation W em (W.prod xm ym) r _
    (splitTest W Slot.new (fun (z : ZFSet.{u} × ZFSet.{u} × _) u w => pair z.2.1 u ∈ F ∧ pair z.2.1 w ∈ G)
      ((Test.edge W Slot.new.up.up.up Slot.new.up (parameter r 0).up.up.up.up).and
        (Test.edge W Slot.new.up.up.up Slot.new (parameter r 1).up.up.up.up)))
  refine ⟨_,rm,?_⟩
  intro i z
  rw [rel_pair]
  constructor
  · rintro ⟨_,_,u,_,d,_,rfl,l,m⟩
    rw [(p i _).mp l,(q i _).mp m]
  rintro rfl
  exact ⟨i.property,pair_mem_prod.mpr ⟨x i,y i⟩,_,W.down xm (x i),_,W.down ym (y i),rfl,
    (p i _).mpr rfl,(q i _).mpr rfl⟩

theorem Compare.combine (W : Space M) (em : e ∈ M) (tm : t ∈ M)
    (sq : Below M (prod t t) t) (c : Compare M t e C) (d : Compare M t e A) :
    Compare M t e (C ∩ A) := by
  refine ⟨inter_mem W c.1 d.1,?_⟩
  intro k m
  obtain ⟨X,p,v,a,x,r⟩ := c.2 k m
  obtain ⟨Y,q,w,b,y,s⟩ := d.2 k m
  refine ⟨_,p.prod W tm sq q,_,pairing W em p.1 q.1 a b x y,
    fun i => pair_mem_prod.mpr ⟨x i,y i⟩,?_⟩
  intro i j
  rw [mem_inter,r,s,pair_inj]
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
