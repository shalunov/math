import OldProjections1795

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

variable {a b d f g i j k : S.{u}}

theorem chain (c : Frame V m) (ha : a ∈ V) (hb : b ∈ V) (hd : d ∈ V)
    (hf : f ∈ V) (fg : SetFunction a b f) (hg : g ∈ V) (gh : SetFunction b d g) :
    ∃ r ∈ V, SetFunction a d r ∧
      ∀ i j k, pairSet i j ∈ f → pairSet j k ∈ g → pairSet i k ∈ r := by
  have u : Relation c (alongList b f g) := fun i j =>
    (con c hb).some (((con c hf).edge i.wk (var c)).and ((con c hg).edge (var c) j.wk))
  have t : MapsTo a d (alongList b f g) := by
    intro i hi
    obtain ⟨j,hj,x⟩ := (fg.2 i hi).1
    obtain ⟨k,hk,y⟩ := (gh.2 j hj).1
    refine ⟨⟨_,hk,_,hj,x,y⟩,?_⟩
    rintro _ _ _ _ ⟨_,_,p,q⟩ ⟨_,_,r,s⟩
    exact unique gh ((PSet.Mem.congr_left (pairSet_congr (unique fg p r) (.refl _))).mp q) s
  obtain ⟨r,hr,w,q⟩ := u.graph ha hd t
  exact ⟨r,hr,w,fun _ _ _ x y =>
    (q _ (typed fg x).1 _ (typed gh y).2).mpr ⟨_,(typed fg x).2,x,y⟩⟩

theorem reverseInj (p : Injection a b f) (u : pairSet i k ∈ f) (w : pairSet j k ∈ f) :
    i.Equiv j := p.2 _ (typed p.1 u).2 _ (typed p.1 u).1 _ (typed p.1 w).1 u w

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}

def siteKey (X : I → Type u) (M : Hull.{u}) (x : Tuple (Axes X M)) :=
  key M (coord X (forget X x))

structure Columns (V : S.{u}) (M : Hull.{u}) (X : I → Type u) (Θ : S.{u}) where
  col : I → S.{u}
  inside : ∀ j, col j ∈ V
  fn : ∀ j, SetFunction (axisSet M (sites X)) Θ (col j)
  same : ∀ j (x y : Tuple (Axes X M)) b d,
    pairSet (siteKey X M x) b ∈ col j → pairSet (siteKey X M y) d ∈ col j →
      (b.Equiv d ↔ x j = y j)

theorem makeColumns (c : Frame V m) (ac : InternalChoice V)
    (ht : segment M θ ∈ V) (s : Slots V M X) (d : DomainsIn V θ v) :
    Nonempty (Columns V M X (segment M θ)) := by
  choose r hr fr edge using s.project
  have emb (i : I) := (injection_iff c ac (s.axis i) ht).mp (d.exact.axes i)
  choose g hg inj using emb
  choose f hf fn app using fun i : I =>
    chain c d.sites (s.axis i) ht (hr i) (fr i) (hg i) (inj i).1
  refine ⟨f,hf,fn,?_⟩
  intro i x y b z bx zy
  have pull (t : Tuple (Axes X M)) (a) (p : pairSet (siteKey X M t) a ∈ f i) :
      pairSet (key M (t i).val) a ∈ g i := by
    have u := edge i _ (s.point t)
    obtain ⟨b,_,q⟩ := ((inj i).1.2 _ (typed (fr i) u).2).1
    exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (unique (fn i)
      (app i _ _ _ u q) p))).mp q
  have a := pull x b bx
  have h := pull y z zy
  constructor
  · intro e
    exact Subtype.ext (s.labels i _ _ (x i).property (y i).property
      (reverseInj (inj i) ((PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mp a) h))
  intro e
  rw [e] at a
  exact unique (inj i).1 a h

end IU1795.Ordinary.Transport
end
