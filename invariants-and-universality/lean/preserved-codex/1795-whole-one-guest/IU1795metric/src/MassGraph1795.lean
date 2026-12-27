import UpperCuts1795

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

variable (L : Rules c W N)
variable {F : Type} [AddCommGroup F] [DecidableEq F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}
open IU179.Packing
variable [Fintype F] [One F] {Q Z δ : S.{u}} {x₀ y₀ z₀ : Site W →₀ F}

def Upper (Q R v t : S.{u}) := ∀ a ∈ R, a ∈ t ↔ ¬Over L Q v a

theorem upperGraph (prices : Prices V N Q) (hu : U₀ ∈ V) :
    ∃ Z ∈ V, ∃ g ∈ V, SetFunction U₀ Z g ∧
      ∀ v t, pairSet v t ∈ g → (∀ z ∈ t, ∃ i j, z.Equiv (rad N i j)) ∧
        ∀ a b, rad N a b ∈ t ↔ ¬Over L Q v (rad N a b) := by
  obtain ⟨P,hp,sq⟩ := c.prod L.omega L.omega
  obtain ⟨Z,hz,power⟩ := c.power hp
  have rel : Relation c (Upper L Q P) := fun a b =>
    (con c hp).all (((var c).mem b.wk).bi (overD L prices.1 a.wk (var c)).neg)
  have sub (t) (ht : t ∈ Z) := PSet.subset_iff.mp ((power _ (c.down hz ht)).mp ht)
  have maps : MapsTo U₀ Z (Upper L Q P) := by
    intro v hv
    constructor
    · obtain ⟨t,ht,p⟩ := separate c hp (fun a => ¬Over L Q v a)
        (overD L prices.1 (con c (c.down hu hv)) (var c)).neg
      exact ⟨_,(power _ ht).mpr (PSet.subset_iff.mpr fun _ h => ((p _).mp h).1),
        fun a ha => (p a).trans (and_iff_right ha)⟩
    intro t ht s hs x y
    apply PSet.Mem.ext
    exact fun a => ⟨fun h => (y a (sub _ ht h)).mpr ((x a (sub _ ht h)).mp h),
      fun h => (x a (sub _ hs h)).mpr ((y a (sub _ hs h)).mp h)⟩
  obtain ⟨g,hg,fn,h⟩ := rel.graph hu hz maps
  refine ⟨Z,hz,g,hg,fn,fun v t e => ?_⟩
  have u := typed fn e
  have p := (h _ u.1 _ u.2).mp e
  refine ⟨?_,fun a b => p _ ((prodPair sq).mpr ⟨N.mem a,N.mem b⟩)⟩
  intro z zh
  obtain ⟨x,hx,y,hy,d⟩ := (sq _).mp (sub _ u.2 zh)
  obtain ⟨i,hi⟩ := N.enum _ hx
  obtain ⟨j,hj⟩ := N.enum _ hy
  exact ⟨i,j,d.trans (pairSet_congr hi hj)⟩

omit [One F] in
theorem massGraph (prices : Prices V N Q) (hu : U₀ ∈ V)
    (space : ∀ v ∈ U₀, Vector V W N F v) :
    ∃ Z ∈ V, ∃ g ∈ V, SetFunction U₀ Z g ∧
      ∀ v t, pairSet v t ∈ g → ∀ x : Site W →₀ F, Reads N v x → Strict N t (mass L x) := by
  obtain ⟨Z,hz,g,hg,fn,p⟩ := upperGraph L prices hu
  refine ⟨_,hz,_,hg,fn,fun v t e x h => ?_⟩
  obtain ⟨shape,test⟩ := p _ _ e
  have read (a b) := (test a b).trans (strictIff L prices (space _ (typed fn e).1) h a b)
  refine ⟨fun z hz => ?_,read⟩
  obtain ⟨a,b,u⟩ := shape _ hz
  refine ⟨a,b,?_,u⟩
  have pos := (mass_nonneg L x).trans_lt ((read a b).mp ((PSet.Mem.congr_left u).mp hz))
  exact Nat.pos_of_ne_zero (fun eq => by simp [dyad,eq] at pos)

end IU1795.Ordinary.Fourth
end
