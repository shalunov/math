import WitnessBounds1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {F I T Z X U P Q E H a b i j t r f β τ : S.{u}} {N : Clock O}
variable {d : Raw.{u}}

def joinedCode (p q τ K β : S.{u}) :=
  pairSet p (pairSet q (pairSet τ (pairSet K β)))

def Attach (V K t b a : S.{u}) :=
  ∃ p ∈ V, ∃ q ∈ V, ∃ τ ∈ V, ∃ β ∈ V,
    Normalize.slot V [false] t p ∧ Normalize.slot V [true,false] t q ∧
    Normalize.slot V [true,true,false] t τ ∧ Normalize.slot V [true] b β ∧
    a.Equiv (joinedCode p q τ K β)

theorem attachD (hk : K ∈ V) (p : Ordinary.T c R x) (q : Ordinary.T c R y)
    (a : Ordinary.T c R z) : D c R (fun i => Attach V K (x i) (y i) (z i)) :=
  ((slotD c [false] p.wk.wk.wk.wk (var c).wk.wk.wk).and
    ((slotD c [true,false] p.wk.wk.wk.wk (var c).wk.wk).and
      ((slotD c [true,true,false] p.wk.wk.wk.wk (var c).wk).and
        ((slotD c [true] q.wk.wk.wk.wk (var c)).and
          (a.wk.wk.wk.wk.eq ((var c).wk.wk.wk.pair ((var c).wk.wk.pair
            ((var c).wk.pair ((con c hk).pair (var c)))))))))).existsV.existsV.existsV.existsV

theorem attachRead (c : Frame V m) (g : d.Sound V) (e : t.Equiv d.code)
    (hu : U ∈ V) (hf : f ∈ V) (hb : β ∈ V) (p : b.Equiv (pack U f β)) :
    Attach V K t b a ↔ a.Equiv (d.indexed K β).code := by
  obtain ⟨_,top,l,r⟩ := g.projected c e
  have read (z) : Normalize.slot V [true] b z ↔ β.Equiv z :=
    (slotEq [true] p).trans (project [] (c.pair hu hf) hb true z)
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,x,y,z,w,k⟩
    exact k.trans (pairSet_congr ((l _).mp x).symm (pairSet_congr ((r _).mp y).symm
      (pairSet_congr ((top _).mp z).symm (pairSet_congr (.refl _) ((read _).mp w).symm))))
  exact fun k => ⟨_,c.pair g.carrier (c.down g.carrier g.unit),_,c.pair g.product g.inverse,
    _,g.topology,_,hb,(l _).mpr (.refl _),(r _).mpr (.refl _),(top _).mpr (.refl _),
    (read _).mpr (.refl _),k⟩

def upgrade (V K Z F t a : S.{u}) :=
  ∃ b ∈ Z, pairSet t b ∈ F ∧ Attach V K t b a

theorem upgradeD (c : Frame V m) (hk : K ∈ V) (hz : Z ∈ V) (hf : F ∈ V) :
    Relation c (upgrade V K Z F) :=
  fun x y => (con c hz).some (((con c hf).edge x.wk (var c)).and (attachD hk x.wk (var c) y.wk))

theorem upgradeRead (c : Frame V m) (g : d.Sound V) (e : t.Equiv d.code)
    (fn : SetFunction T Z F) (edge : pairSet t b ∈ F)
    (hu : U ∈ V) (hf : f ∈ V) (hb : β ∈ V) (p : b.Equiv (pack U f β)) :
    upgrade V K Z F t a ↔ a.Equiv (d.indexed K β).code := by
  constructor
  · rintro ⟨_,_,q,h⟩
    exact (attachRead c g e hu hf hb ((unique fn q edge).trans p)).mp h
  exact fun h => ⟨_,(typed fn edge).2,edge,(attachRead c g e hu hf hb p).mpr h⟩

end IU1795.Ordinary.Weight
end
