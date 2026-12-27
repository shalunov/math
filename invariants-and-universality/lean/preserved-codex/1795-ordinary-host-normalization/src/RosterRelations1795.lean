import TupleLookup1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

variable {h a b i j : S.{u}} {d : Row.{u}}

def carrierAt (V L h x : S.{u}) := ∃ X ∈ V, fieldAt V L [false,false] h X ∧ x ∈ X

def multAt (V L h x y z : S.{u}) :=
  ∃ f ∈ V, fieldAt V L [true,false,false] h f ∧ pairSet (pairSet x y) z ∈ f

def openAt (V L h i x : S.{u}) :=
  ∃ f ∈ V, fieldAt V L [true,true,true,true] h f ∧
    ∃ U ∈ V, pairSet i U ∈ f ∧ x ∈ U

theorem carrierD (c : Frame V m) (hl : L ∈ V) : Relation c (carrierAt V L) :=
  fun a b => ((fieldD c hl _ a.wk (var c)).and (b.wk.mem (var c))).existsV

theorem multD {w : A → S.{u}} (hl : L ∈ V)
    (a : T c R w) (b : T c R x) (e : T c R y) (f : T c R z) :
    D c R (fun t => multAt V L (w t) (x t) (y t) (z t)) :=
  ((fieldD c hl _ a.wk (var c)).and ((var c).edge (b.wk.pair e.wk) f.wk)).existsV

theorem openD (hl : L ∈ V) (a : T c R x) (b : T c R y) (e : T c R z) :
    D c R (fun t => openAt V L (x t) (y t) (z t)) :=
  ((fieldD c hl _ a.wk (var c)).and
    ((((var c).wk.edge b.wk.wk (var c)).and (e.wk.wk.mem (var c))).existsV)).existsV

theorem decode (c : Frame V m) (l : Listed V K J L W Y) (p : Entry V K L Y h d) :
    (∀ x, carrierAt V L h x ↔ x ∈ d.X) ∧
    (∀ x y z, multAt V L h x y z ↔ d.times x y z) ∧
    (∀ i x, openAt V L h i x ↔ d.atIndex i x) := by
  obtain ⟨a,_,b,t⟩ := projections c l p
  refine ⟨fun x => ?_,fun x y z => ?_,fun i x => ?_⟩
  · exact ⟨fun ⟨_,_,e,u⟩ => (PSet.Mem.congr_right ((a _).mp e)).mpr u,
      fun u => ⟨_,p.laws.carrier,(a _).mpr (.refl _),u⟩⟩
  · exact ⟨fun ⟨_,_,e,u⟩ => (PSet.Mem.congr_right ((b _).mp e)).mpr u,
      fun u => ⟨_,p.laws.product,(b _).mpr (.refl _),u⟩⟩
  constructor
  · rintro ⟨_,_,e,U,_,q,u⟩
    have r := (PSet.Mem.congr_right ((t _).mp e)).mpr q
    exact ⟨U,(typed p.laws.indexed r).2,r,u⟩
  rintro ⟨U,o,f,u⟩
  exact ⟨_,p.laws.basis,(t _).mpr (.refl _),U,c.down p.laws.topology o,f,u⟩

theorem memberPair {r : S.{u} → S.{u} → Prop} {s : S.{u}} (q : Members a b s r) :
    pairSet i j ∈ s ↔ i ∈ a ∧ j ∈ b ∧ r i j := by
  constructor
  · intro e
    obtain ⟨_,hx,_,hy,eq⟩ := q.1 _ e
    obtain ⟨u,v⟩ := groundPair_inj eq
    have x := (PSet.Mem.congr_left u).mpr hx
    have y := (PSet.Mem.congr_left v).mpr hy
    exact ⟨x,y,(q.2 _ x _ y).mp e⟩
  exact fun ⟨x,y,f⟩ => (q.2 _ x _ y).mpr f

theorem prodPair {s : S.{u}} (p : ∀ t, t ∈ s ↔ ∃ x ∈ a, ∃ y ∈ b, t.Equiv (pairSet x y)) :
    pairSet i j ∈ s ↔ i ∈ a ∧ j ∈ b := by
  rw [p]
  constructor
  · rintro ⟨_,hx,_,hy,eq⟩
    obtain ⟨u,v⟩ := groundPair_inj eq
    exact ⟨(PSet.Mem.congr_left u).mpr hx,(PSet.Mem.congr_left v).mpr hy⟩
  exact fun ⟨x,y⟩ => ⟨_,x,_,y,.refl _⟩

end IU1795.Ordinary.Normalize
end
