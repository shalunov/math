import CrossDigits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

open StemCode
variable {π b₀ F : V.obj}

theorem grid_exists (V : ZFCModel.{0}) : ∃ π, Grid V π := by
  obtain ⟨T,h⟩ := V.cartesian V.omega V.omega
  obtain ⟨π,m,i⟩ := V.omega_square h
  exact ⟨π,T,h,m,i⟩

/-- Code the membership matrix of the copy or the rows of any given table.
In both cases b is the same internal enumeration of the candidate. -/
def Matrix (V : ZFCModel.{0}) (π b F r : V.obj) :=
  ∀ i n, V.mem i V.omega → V.mem n V.omega →
    (Bit V π r i n ↔ ∃ x y, V.atPair F i x ∧ V.atPair b n y ∧ V.mem y x)

theorem matrix (k : Grid V π) (b F : V.obj) : ∃ r, V.mem r (C V) ∧ Matrix V π b F r := by
  obtain ⟨r,h⟩ := V.cut V.omega (push π (push F (V.env b)))
    (fun s => ∃ i n, Address V (s 1) i n (s 0) ∧
      ∃ x y, V.atPair (s 2) i x ∧ V.atPair (s 3) n y ∧ V.mem y x)
    (by unfold Address; int16410)
  refine ⟨r,(V.laws.power_spec _ _).mpr (fun _ t => ((h _).mp t).1),?_⟩
  intro i n hi hn
  constructor
  · rintro ⟨z,hz,a⟩
    obtain ⟨u,v,t,l⟩ := ((h z).mp hz).2
    obtain ⟨rfl,rfl⟩ := k.unique a t
    exact l
  · intro l
    obtain ⟨z,hz,a⟩ := k.total hi hn
    exact ⟨z,(h z).mpr ⟨hz,i,n,a,l⟩,a⟩

theorem matrix_at {U H r i n : V.obj} (m : V.Map b₀ V.omega U) (k : V.Map F V.omega H)
    (c : Matrix V π b₀ F r) (hi : V.mem i V.omega) (hn : V.mem n V.omega) :
    Bit V π r i n ↔ V.mem (V.app b₀ n) (V.app F i) := by
  rw [c i n hi hn]
  constructor
  · rintro ⟨x,y,v,w,h⟩
    rw [map_at m w,map_at k v]
    exact h
  exact fun h => ⟨_,_,(k.2 _ hi).2,(m.2 _ hn).2,h⟩

theorem coded_copy {U : V.obj} (c : Copy M V U) (w : WellFounded V.mem) :
    ∃ b π r, V.Map b V.omega U ∧ V.Onto b V.omega U ∧ Grid V π ∧ V.mem r (C V) ∧
      (∀ x, ∃ n, V.app b (numeral V n) = c.j x) ∧
      ∀ i n x y, V.mem i V.omega → V.mem n V.omega → V.app b i = c.j x → V.app b n = c.j y →
        (Bit V π r i n ↔ M.mem y x) := by
  obtain ⟨b,m,o,h⟩ := c.enumerated w
  obtain ⟨π,k⟩ := grid_exists V
  obtain ⟨r,v,a⟩ := matrix k b b
  refine ⟨b,π,r,m,o,k,v,h,?_⟩
  intro i n x y hi hn hx hy
  rw [matrix_at m m a hi hn,hx,hy,c.relation]

end IU13B2.Dyadic.Cross
