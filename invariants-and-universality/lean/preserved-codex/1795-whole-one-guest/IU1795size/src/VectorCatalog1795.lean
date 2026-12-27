import GraphCatalog1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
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

variable {U P A₁ I δ Z e o Q X : S.{u}}

def omegaCat : Catalog.{u} := ords ℵ₀
def rows (θ : Cardinal.{u}) := lists (pairs omegaCat (ords θ))
def faces (θ : Cardinal.{u}) := pairs omegaCat (rows θ)
def blocks (θ : Cardinal.{u}) := pairs (pairs omegaCat (faces θ)) omegaCat
def vectors (θ : Cardinal.{u}) := lists (pairs (blocks θ) omegaCat)
def labels (θ : Cardinal.{u}) := pairs (vectors θ) omegaCat

theorem labelSize (h : ℵ₀ ≤ θ) : #(labels θ).Ix ≤ θ := by
  have u : #omegaCat.Ix ≤ θ := (mk_ord_toType _).le.trans h
  have v : #(ords θ).Ix ≤ θ := (mk_ord_toType _).le
  exact pairSize (C := vectors θ) (D := omegaCat) h
    (listSize (C := pairs (blocks θ) omegaCat) h (pairSize h
      (pairSize (C := pairs omegaCat (faces θ)) (D := omegaCat) h
        (pairSize h u (pairSize (C := omegaCat) (D := rows θ) h u
          (listSize (C := pairs omegaCat (ords θ)) h (pairSize h u v)))) u) u)) u

structure Laws (M : Hull.{u}) (θ : Cardinal.{u}) : Prop where
  one : PairLaw omegaCat (ords θ) M
  two : ListLaw (pairs omegaCat (ords θ)) M
  three : PairLaw omegaCat (rows θ) M
  four : PairLaw omegaCat (faces θ) M
  five : PairLaw (pairs omegaCat (faces θ)) omegaCat M
  six : PairLaw (blocks θ) omegaCat M
  seven : ListLaw (pairs (blocks θ) omegaCat) M
  eight : PairLaw (vectors θ) omegaCat M

variable {Pos : Type u} [Preorder Pos]

theorem lawsClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → Laws M θ := by
  filter_upwards [pairClub e₀ κ θ omegaCat (ords θ), listLaw (pairs omegaCat (ords θ)),
    pairClub e₀ κ θ omegaCat (rows θ),pairClub e₀ κ θ omegaCat (faces θ),
    pairClub e₀ κ θ (pairs omegaCat (faces θ)) omegaCat,
    pairClub e₀ κ θ (blocks θ) omegaCat,listLaw (pairs (blocks θ) omegaCat),
    pairClub e₀ κ θ (vectors θ) omegaCat] with M a b d e f g h i F G m l
  exact ⟨a _ _ _ l,b,d _ _ _ l,e _ _ _ l,f _ _ _ l,g _ _ _ l,h,i _ _ _ l⟩

variable {axes : DomainsOn V (segment M ℵ₀) (segment M θ) K}
  {clk : Clock (segment M ℵ₀)}

theorem cellRep (r : Laws M θ) (clk : Clock (segment M ℵ₀))
    (down : ∀ i ∈ segment M ℵ₀, Normalize.sub i (segment M ℵ₀))
    (idx : Cells axes I W) (ha : a ∈ W) : (blocks θ).rep M a := by
  obtain ⟨n,_,t,q,w,hw,x⟩ := idx.shape _ ha
  obtain ⟨hn,_,i,hi,f,_,u,d,_,cut,fn⟩ := (memberPair axes.faceRows).mp q
  have rep := graphRep r.one r.two (subsetRows (ordinalRows clk down hn)
    (fun _ v => (cut.1 _ v).1)) fn
    (fun _ v => ordRep (down _ hn _ (cut.1 _ v).1)) (fun _ v => ordRep v)
  exact (r.five _ _ (r.four _ _ (ordRep hn)
    ((r.three _ _ (ordRep (down _ hn _ hi)) rep).move u)) (ordRep hw)).move x

theorem vectorRep {F : Type} [Fintype F] [Zero F] (r : Laws M θ)
    (down : ∀ i ∈ segment M ℵ₀, Normalize.sub i (segment M ℵ₀))
    (idx : Cells axes I W) (ha : Transport.Vector V W clk F a) : (vectors θ).rep M a := by
  obtain ⟨s,_,ss,fin,fn,_⟩ := ha
  exact graphRep r.six r.seven (supportRows clk down fin) fn
    (fun _ v => cellRep r clk down idx (ss _ v))
    (fun _ v => ordRep (down _ (clk.mem _) _ v))

end IU1795.Ordinary.Size
end
