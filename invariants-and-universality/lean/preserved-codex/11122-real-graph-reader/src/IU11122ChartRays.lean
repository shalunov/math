import IU11122QuadCut

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem chart_cross (cy : Cut V.toSets y) (mp : V.mem p y) (pq : PosRat V.toSets q)
    (nq : ¬ V.mem q y) : RatLT V.toSets p q := by
  obtain ⟨a,c,_,pc,rfl⟩ := read_pos (cy.2.1 _ mp).1
  obtain ⟨u,v,pu,pv,rfl⟩ := read_pos pq
  exact (frac_lt pc pv).mpr (strict_cross cy pc pv mp nq pu)

def Above4 (V : ZFCModel.{0}) (y q : V.obj) :=
  PosRat V.toSets q ∧ ∃ r, PosRat V.toSets r ∧ ¬ V.mem r y ∧ RatLT V.toSets r q

theorem dAbove4 (V : ZFCModel.{0}) (y q : Nat) :
    V.D (fun z => Above4 V (z y) (z q)) := by
  unfold Above4
  repeat' first | apply dRat | apply dLt | apply D.neg | apply D.atom | apply D.both | apply D.some

theorem upper_out (cy : Cut V.toSets y) (h : Above4 V y q) : ¬ V.mem q y :=
  fun m => let ⟨_,_,pr,nr,l⟩ := h; nr (cy.2.2 _ _ pr m l)

theorem filled (cy : Normalized V y) : ∃ p q, V.mem p y ∧ Above4 V y q := by
  obtain ⟨p,mp⟩ := inhabited_of_ne (V := V) cy.2.1
  obtain ⟨r,⟨pr,l⟩,nr⟩ := normal_gap cy
  exact ⟨p,_,mp,upper_one V,r,pr,nr,l⟩

theorem chart_open_ray (ch : CantorChart V d I F) (sb : V.sub b V.omega)
    (mp : V.mem p (V.app F b)) :
    ∃ n, V.mem n V.omega ∧ ∀ c, V.sub c V.omega → SameBits V b c n → V.mem p (V.app F c) := by
  obtain ⟨f,hf,lf⟩ := ch.2.2.2 b sb
  obtain ⟨pp,i,h⟩ := (limit4_spec ch.1 hf lf).mp mp
  refine ⟨_,i.num,?_⟩
  intro c sc eq
  obtain ⟨g,hg,lg⟩ := ch.2.2.2 c sc
  refine (limit4_spec ch.1 hg lg).mpr ⟨pp,i,?_⟩
  unfold bandRat at *
  rw [← prefix_num hf hg i eq]
  exact h

theorem chart_mesh (ch : CantorChart V d I F) (sb : V.sub b V.omega)
    (h : Above4 V (V.app F b) q) :
    ∃ n, V.mem n V.omega ∧ ∀ c, V.sub c V.omega → SameBits V b c n → ¬ V.mem q (V.app F c) := by
  obtain ⟨pq,r,pr,nr,l⟩ := h
  obtain ⟨a,v,pa,pv,rfl⟩ := read_pos pr
  obtain ⟨c,w,_,pw,rfl⟩ := read_pos pq
  have lt := (frac_lt pv pw).mp l
  let i := v*w
  let m := scale4 ch.1 i
  have pm := scale_positive ch.1 i
  have large : v*w < m := scale_growth ch.1 i
  refine ⟨_,i.num,?_⟩
  intro t st eq hit
  obtain ⟨f,hf,lf⟩ := ch.2.2.2 b sb
  obtain ⟨g,hg,lg⟩ := ch.2.2.2 t st
  let k := numerator4 hf i
  have lo : k*v ≤ a*m := le_of_not_gt fun h =>
    nr ((limit4_spec ch.1 hf lf).mpr ⟨positive pa pv,i,(frac_lt pv pm).mpr h⟩)
  have hi : c*m < (k+1)*w := by
    have hu := band_upper ch.1 hg lg hit i
    unfold bandRat at hu
    rw [← prefix_num hf hg i eq] at hu
    exact (frac_lt pw pm).mp hu
  have bad : a*w*m + m ≤ a*w*m + v*w := by
    calc
      _ = (a*w+1)*m := by ring
      _ ≤ c*v*m := mul_le_mul_of_nonneg_right (step_le.mpr lt) pm.le
      _ = c*m*v := by ring
      _ ≤ (k+1)*w*v := (times_lt hi pv).le
      _ = k*v*w + v*w := by ring
      _ ≤ a*m*w + v*w := add_le_add_left (mul_le_mul_of_nonneg_right lo pw.le) _
      _ = _ := by ring
  exact (plus_strict large _).not_ge bad

def ClosePrefix (V : ZFCModel.{0}) (U F y b n : V.obj) :=
  ∀ p q, V.mem p y → Above4 V y q →
    ∃ c w, V.mem c U ∧ SameBits V b c n ∧ V.atPair F c w ∧ V.mem p w ∧ ¬ V.mem q w

theorem dClosePrefix (V : ZFCModel.{0}) (U F y b n : Nat) :
    V.D (fun z => ClosePrefix V (z U) (z F) (z y) (z b) (z n)) := by
  unfold ClosePrefix SameBits
  repeat' first | apply dAbove4 | apply D.atom | apply D.atPair | apply D.both | apply D.neg |
    apply D.iff | apply D.imp | apply D.some | apply D.every

theorem lower_closure (ch : CantorChart V d I F) (su : V.sub U (V.power V.omega))
    (cy : Normalized V y) (cl : ClosePrefix V U F y b n)
    (h : ∀ c, V.sub c V.omega → SameBits V b c n → ¬ V.mem p (V.app F c)) : ¬ V.mem p y := by
  intro m
  obtain ⟨_,q,_,hq⟩ := filled cy
  obtain ⟨c,w,mc,eq,e,mp,_⟩ := cl p q m hq
  exact h c ((V.laws.power_spec _ _).mp (su _ mc)) eq ((map_at ch.2.2.1 e).symm ▸ mp)

theorem upper_closure (ch : CantorChart V d I F) (su : V.sub U (V.power V.omega))
    (cy : Normalized V y) (cl : ClosePrefix V U F y b n)
    (h : ∀ c, V.sub c V.omega → SameBits V b c n → V.mem q (V.app F c)) : ¬ Above4 V y q := by
  intro u
  obtain ⟨p,_,mp,_⟩ := filled cy
  obtain ⟨c,w,mc,eq,e,_,nq⟩ := cl p q mp u
  exact nq ((map_at ch.2.2.1 e) ▸ h c ((V.laws.power_spec _ _).mp (su _ mc)) eq)

end
end IU11122
