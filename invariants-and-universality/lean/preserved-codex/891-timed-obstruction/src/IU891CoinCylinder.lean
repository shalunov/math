import IU891CoinProbability
import IU892CutSums

/-! Exact mass of an arbitrary model-finite binary graph cylinder at
    every dyadic threshold. No restriction to standard lengths. -/
open IU823FO (Model N S)
open IU.SmallTests
open IU822Internal IU822Internal.DiagProb
open IU862.Native.Bridge
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y n i j k l μ : M.obj}

open IU823FO (Num V D Sle refl plus)
open IU821FO (pow stretch stretchD stretch_zero stretch_s pow_pos)

theorem power_value (n : N M) (h : twoPower n.v d) : d = (pow n).v := by
  obtain ⟨_,_,m,f,Y,o,j,_,g,z,t,x,u,s⟩ := h
  obtain rfl := zero_iff.mp z
  obtain rfl := succ_iff.mp t
  have G := graph_iff.mp g
  have e (k : N M) : k ≤ n → IU823FO.read M f k.v = (pow k).v := by
    apply D.ind (r := fun i => i ≤ n → IU823FO.read M f i.v = (pow i).v) _ _ _ k
    · have i := Num.norm (V.root M)
      exact (i.le (Num.const n)).imp (((V.const f).rd i.v).eq ((stretchD (Num.const 1) i).v))
    · intro _
      rw [pow,stretch_zero]
      exact ((app_read G).mp x).2.symm
    · intro i ih l
      have y := Sle.mp l
      obtain ⟨r,c,d,sr,v,w,p⟩ := s _ y
      obtain rfl := succ_iff.mp sr
      rw [((app_read G).mp v).2,ih (.inr y)] at p
      rw [pow,stretch_s]
      exact ((app_read G).mp w).2.symm.trans ((add_iff (pow i) (pow i)).mp p)
  exact ((app_read G).mp u).2.trans (e n (refl n))

theorem cylinder_mass (hm : fairCoin μ) (hc : CantorSpace c M.omega)
    (n : N M) (ht : MapTo t n.v M.two) (ha : Cylinder a t c) (i j : N M) :
    PositiveAt μ a i.v (pow j).v ↔ stretch i n < pow j := by
  obtain ⟨r,hr,e⟩ := extend_short ht
  have sub : Sub t r := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := ((map_iff.mp ht).1 p).mp hp
    exact get_iff.mp (e k hk (IU823FO.N.ok (M:=M) ⟨k,(omega M).closed (zf M) n.ok _ hk⟩))
  have b := (binary_mem hc r).mp ((cantor_iff hc r).mpr hr)
  obtain ⟨A,v,o,l,d,q,m,z,s,g,y⟩ := hm.2 r n.v b (nat_iff.mpr n.ok)
  obtain rfl := zero_iff.mp z
  obtain rfl := succ_iff.mp s
  obtain rfl := power_value n g
  have eq := M.ext A a fun x => (((cyl_iff hc n.ok hr ht sub).mp q) x).trans (ha x).symm
  subst A
  have frac : fraction i.v (pow j).v := rat_iff.mpr ⟨i.ok,(pow j).ok,(0 : N M).v,pow_pos j⟩
  have p : PositiveAt μ a i.v (pow j).v ↔ app v i.v (pow j).v := by
    rw [positive_iff]
    constructor
    · rintro ⟨u,hu,g⟩
      rwa [Maximal.measure_unique hm.1 m hu]
    · exact fun h => ⟨v,m,h⟩
  have scale : IU862.Native.Arithmetic.times i (pow n) = stretch i n := by
    rw [IU862.Native.Arithmetic.mul_comm]
    exact IU892Transfer.times_pow i n
  rw [p,y.2.2 _ _ frac,← scale]
  exact lower_iff i (pow j) (pow n)

end IU891.Timed
