import IU845DyadicLink
import IU845FibreLink
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

variable {H T U ν I N : M}

structure Chart (w C c f g : M) : Prop where
  mf : IU844.Maps f C c
  mg : IU844.Maps g c C
  inv : ∀ x y, At f x y ↔ At g y x
  pref : ∀ x y a b n, At f x a → At f y b → n ∈ₘ w →
    (MatchBits n x y ↔ IU844.PrefixEq a b n)

def Pull (C f U H : M) := Relation C C H ∧
  ∀ x y a b, At f x a → At f y b → (At H x y ↔ At U a b)

theorem Chart.pull (ch : Chart w C c f g) (Z : ZF M) (U : M) :
    ∃! H, Pull C f U H := by
  let P (x y : M) := ∃ a b, At f x a ∧ At f y b ∧ At U a b
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by unfold P; by_formula
  obtain ⟨H,r,e⟩ := Z.relation C C P d
  have he (x y a b) (xa : At f x a) (yb : At f y b) : At H x y ↔ At U a b := by
    refine (e x y (ch.mf.1.domain xa) (ch.mf.1.domain yb)).trans ⟨?_,
      fun ab => ⟨a,b,xa,yb,ab⟩⟩
    rintro ⟨u,t,xu,yt,ut⟩
    exact ch.mf.1.unique xu xa ▸ ch.mf.1.unique yt yb ▸ ut
  refine ⟨H,⟨r,he⟩,?_⟩
  intro T pt
  have sub {A B} (hA : Pull C f U A) (hB : Pull C f U B) : Sub A B := by
    intro p pa
    obtain ⟨x,y,xc,yc,op⟩ := hA.1 p pa
    obtain ⟨a,xa⟩ := ch.mf.1.total xc
    obtain ⟨b,yb⟩ := ch.mf.1.total yc
    obtain ⟨t,tb,opt⟩ := (hB.2 _ _ _ _ xa yb).mpr
      ((hA.2 _ _ _ _ xa yb).mp ⟨p,pa,op⟩)
    exact Z.uniqueOP opt op ▸ tb
  exact Z.same (sub pt ⟨r,he⟩) (sub ⟨r,he⟩ pt)

theorem Chart.isOpen (ch : Chart w C c f g) (Z : ZF M) (hw : Omega w)
    (pu : Pull C f U H) (op : IU844.OpenSquare w c U) : OpenSquare w C H := by
  refine ⟨pu.1,?_⟩
  intro x y xc yc xy
  obtain ⟨a,xa⟩ := ch.mf.1.total xc
  obtain ⟨b,yb⟩ := ch.mf.1.total yc
  obtain ⟨i,j,iw,jw,u⟩ := op.2 a b (ch.mf.2 _ _ xc xa) (ch.mf.2 _ _ yc yb)
    ((pu.2 _ _ _ _ xa yb).mp xy)
  obtain ⟨n,nw,le,le'⟩ : ∃ n, n ∈ₘ w ∧ Sub i n ∧ Sub j n := by
    rcases Z.compareNat hw i iw j jw with rfl|ij|ji
    · exact ⟨i,iw,fun _ h => h,fun _ h => h⟩
    · exact ⟨j,jw,Z.natTrans hw j jw i ij,fun _ h => h⟩
    · exact ⟨i,iw,fun _ h => h,Z.natTrans hw i iw j ji⟩
  refine ⟨n,nw,?_⟩
  intro r t rc tc xr yt
  obtain ⟨s,rs⟩ := ch.mf.1.total rc
  obtain ⟨v,tv⟩ := ch.mf.1.total tc
  exact (pu.2 _ _ _ _ rs tv).mpr (u s v (ch.mf.2 _ _ rc rs) (ch.mf.2 _ _ tc tv)
    ((ch.pref _ _ _ _ _ xa rs iw).mp fun k ki => xr k (le k ki))
    ((ch.pref _ _ _ _ _ yb tv jw).mp fun k kj => yt k (le' k kj)))

def CoinLink (f μ ν : M) := ∀ A B v, At ν A v → IU844.Preimage f A B → At μ B v

theorem Chart.level (ch : Chart w C c f g) (Z : ZF M) (hw : Omega w)
    (fair : Fair w C o μ) (link : CoinLink f μ ν) (nw : n ∈ₘ w)
    (pu : Pull C f U H) (lev : IU844.Level w c ν n U) : Level w C μ n H := by
  refine ⟨ch.isOpen Z hw pu lev.1,?_⟩
  intro t tc
  obtain ⟨b,tb⟩ := ch.mf.1.total tc
  obtain ⟨A,v,d,hor,av,dy,bnd⟩ := lev.2 b (ch.mf.2 _ _ tc tb)
  obtain ⟨S,pre⟩ := (sameZF Z).preimage ch.mf.1 A
  obtain ⟨B,cb⟩ := Z.cylinder C n t
  obtain ⟨u,bu,du⟩ := fairCyl Z hw fair nw tc cb
  obtain rfl := dy.unique du (sameZF Z) hw
  refine ⟨S,v,t,B,_,?_,link A S v av pre,tc,cb,bu,bnd⟩
  intro x
  constructor
  · intro xs
    obtain ⟨a,aa,xa⟩ := (pre x).mp xs
    exact ⟨ch.mf.1.domain xa,(pu.2 _ _ _ _ xa tb).mpr ((hor a).mp aa).2⟩
  · rintro ⟨xc,xt⟩
    obtain ⟨a,xa⟩ := ch.mf.1.total xc
    exact (pre x).mpr ⟨a,(hor a).mpr ⟨ch.mf.2 _ _ xc xa,(pu.2 _ _ _ _ xa tb).mp xt⟩,xa⟩
end IU845.Join
