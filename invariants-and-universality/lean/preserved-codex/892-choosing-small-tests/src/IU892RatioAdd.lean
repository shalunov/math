import IU892SumRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

include hm in
theorem common_upper (m d : N B) (d0 : 0 < d) (r : m = 0 ∨ RatioAt mu k a m.v d.v w) :
    ∃ p q : N B, AboveMass Z hw mu k p q ∧
    ∀ u v : N B, AboveMass Z hw mu k u v → times u q ≤ times p v →
      (times m u = 0 ∨ PositiveAt mu a (times m u).v (times d v).v) := by
  rcases r with rfl|h
  · exact ⟨1,1,above_one Z hw hm k,fun u _ _ _ => .inl (time_zero u)⟩
  obtain ⟨_,p,q,b,t⟩ := (ratio_read Z hw hm m d).mp h
  exact ⟨p,q,b,fun u v e lt => .inr (ratio_change Z hw hm m d p q u v d0 e.2.1 lt t)⟩

include hm in
theorem ratio_added (ba : BorelSet a c w) (bb : BorelSet b c w)
    (dis : DisjointIn a b) (jv : JoinSet v a b) (i j : N B) (j0 : 0 < j) :
    RatioAt mu k v i.v j.v w ↔ SumRead Z hw
      (fun x y => RatioAt mu k a x.v y.v w) (fun x y => RatioAt mu k b x.v y.v w) i j := by
  rw [ratio_read Z hw hm i j,and_iff_right j0]
  constructor
  · rintro ⟨p,q,r,h⟩
    obtain ⟨m,n,d,d0,s,t,l⟩ := (added_iff Z hw hm ba bb dis jv _ _ (time_pos j0 r.2.1)).mp h
    refine ⟨times m q,times n q,times d p,time_pos d0 r.1,
      s.imp (fun e => by rw [e,time_zero]) (lift_bound Z hw hm r m d),
      t.imp (fun e => by rw [e,time_zero]) (lift_bound Z hw hm r n d),?_⟩
    rw [times_comm d p,← times_assoc,← times_plus,times_rotate (plus m n) q j,times_assoc (plus m n) j q]
    exact l
  rintro ⟨m,n,d,d0,s,t,l⟩
  obtain ⟨p,q,r,g⟩ := common_upper Z hw hm m d d0 s
  obtain ⟨u,v',r',g'⟩ := common_upper Z hw hm n d d0 t
  have step (x y : N B) (e : AboveMass Z hw mu k x y)
      (l₁ : times x q ≤ times p y) (l₂ : times x v' ≤ times u y) :
      PositiveAt mu v (times i x).v (times j y).v := by
    refine (added_iff Z hw hm ba bb dis jv _ _ (time_pos j0 e.2.1)).mpr
      ⟨_,_,_,time_pos d0 e.2.1,g x y e l₁,g' x y e l₂,?_⟩
    rw [← times_plus,mul_exchange i x d y,mul_exchange (plus m n) x j y]
    exact times_lt (time_pos e.1 e.2.1) l
  rcases total (times p v') (times u q) with e|e
  · exact ⟨p,q,r,step _ _ r (refl _) e⟩
  exact ⟨u,v',r',step _ _ r' (.inr e) (refl _)⟩

include Z hw hm in
theorem ratio_addcuts (ba : BorelSet a c w) (bb : BorelSet b c w)
    (dis : DisjointIn a b) (jv : JoinSet v a b) (u : RatioCut p mu k a w)
    (t : RatioCut q mu k b w) (s : RatioCut r mu k v w) : AddCuts r p q w := by
  intro i j d
  let I : N B := ⟨i,d.1⟩
  let J : N B := ⟨j,d.2.1⟩
  refine (s.2 _ _).trans ((ratio_added Z hw hm ba bb dis jv I J (as_pos Z hw d.2.2)).trans ?_)
  refine Iff.trans ?_ (sum_iff Z hw I J).symm
  simp only [SumRead,u.2,t.2]

#print axioms ratio_addcuts
end IU892Transfer
