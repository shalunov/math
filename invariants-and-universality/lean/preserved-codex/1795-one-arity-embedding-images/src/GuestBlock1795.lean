import BasisImages1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}
variable {I : Type u} {X : I → Type u} {n : ℕ} {p : Fin n ≃ I}
  {face : I → S.{u}} {l : List I}

/-- Guest sums use the supplied unit and addition graph, in the
right-associated order of Hosts.actual. -/
def block (g : Raw.{u}) (A k : S.{u}) (face : I → S.{u}) : List I → S.{u} → Prop
  | [], z => z.Equiv g.e
  | i :: is, z => ∃ x, pairSet (pairSet (face i) k) x ∈ A ∧
      ∃ y, block g A k face is y ∧ g.times x y z

theorem blockMem (s : AdditiveGuest V g) (u : block g A k face l z) : z ∈ g.X := by
  cases l with
  | nil => exact (PSet.Mem.congr_left (show z.Equiv g.e from u)).mpr s.sound.unit
  | cons =>
    obtain ⟨_,_,_,_,op⟩ := u
    exact (s.factors op).2.2

theorem blockTotal (s : AdditiveGuest V g) (v : Vectors V Z O g P A)
    (hk : k ∈ O) (sites : ∀ i, face i ∈ Z) (l : List I) :
    ∃ z ∈ g.X, block g A k face l z := by
  induction l with
  | nil => exact ⟨_,s.sound.unit,PSet.Equiv.refl _⟩
  | cons i is ih =>
    obtain ⟨_,hx,e⟩ := (v.vectors.2 _ ((prodPair v.product).mpr ⟨sites i,hk⟩)).1
    obtain ⟨_,hy,w⟩ := ih
    obtain ⟨_,hz,op⟩ := s.total hx hy
    exact ⟨_,hz,_,e,_,w,op⟩

theorem blockUnique (s : AdditiveGuest V g) (v : Vectors V Z O g P A)
    (u : block g A k face l z) (w : block g A k face l y) : z.Equiv y := by
  induction l generalizing z y with
  | nil =>
    simp only [block] at u w
    exact u.trans w.symm
  | cons i is ih =>
    obtain ⟨_,ax,_,bx,op⟩ := u
    obtain ⟨_,ay,_,by',op'⟩ := w
    have e := pairSet_congr (unique v.vectors ax ay) (ih bx by')
    exact s.det ((PSet.Mem.congr_left (pairSet_congr e (.refl z))).mp op) op'

variable (s : AdditiveGuest V g) (q : Hom V g d E)
  (law : (d.indexed K β).Laws V K) (r : Reads H h (d.indexed K β))
  (v : Vectors V Z O g P A) (img : PointImages H h Z O g d P A E F)
include s q law r v img

theorem readBlock (u : block g A k face l z) (w : S.{u}) :
    H.actual h F k face l w ↔ pairSet z w ∈ E := by
  induction l generalizing z w with
  | nil =>
    change z.Equiv g.e at u
    exact (q.readOne s law r).trans (PSet.Mem.congr_left (pairSet_congr u (.refl w))).symm
  | cons i is ih =>
    obtain ⟨x,ax,y,sy,op⟩ := u
    constructor
    · rintro ⟨_,_,_,e,_,_,a,m⟩
      exact (q.readMul s law r op ((img.given v q ax).mp e) ((ih sy _).mp a)).mp m
    intro e
    obtain ⟨x',hx',ex⟩ := (q.inj.1.2 _ (typed v.vectors ax).2).1
    obtain ⟨y',hy',ey⟩ := (q.inj.1.2 _ (blockMem s sy)).1
    exact ⟨x',r.pool _ hx',(r.pt _).mpr hx',(img.given v q ax).mpr ex,
      y',r.pool _ hy',(ih sy _).mpr ey,(q.readMul s law r op ex ey).mpr e⟩

theorem actualImage (u : block g A k face l z) :
    ∃ w ∈ H.pool, H.pt h w ∧ pairSet z w ∈ E ∧ H.actual h F k face l w := by
  obtain ⟨w,hw,e⟩ := (q.inj.1.2 _ (blockMem s u)).1
  exact ⟨w,r.pool _ hw,(r.pt _).mpr hw,e,(readBlock s q law r v img u _).mpr e⟩

theorem actualUnique (hk : k ∈ O) (sites : ∀ i, face i ∈ Z)
    (a : H.actual h F k face l x) (e : H.actual h F k face l y) : x.Equiv y := by
  obtain ⟨_,_,u⟩ := blockTotal s v hk sites l
  exact unique q.inj.1 ((readBlock s q law r v img u _).mp a) ((readBlock s q law r v img u _).mp e)

end IU1795.Ordinary.Images
end
