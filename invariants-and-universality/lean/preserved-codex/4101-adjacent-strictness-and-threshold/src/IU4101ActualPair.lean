import IU4101RunEvaluation
import IU4101RichCoupled
import IU4101GroundOutput
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101Chart IU4101CodedForce IU4101InternalCollapse IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {p : Real M} {b c T A₀ L O g : M.obj}
variable {s : Setting M} {π : PresentationIn s p b c T A₀ L O}
variable {W Slots A d P G Q J B B' U U' R At N Z R' At' N' Z' H S S' e
  D E X Y r F V' r' F' V'' V₀ K p₀ q₀ z₀ f ranks : (inner p).obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem actual_pair {α : WiringData (inner p)}
    (lay : IU4101Rich.Layout α π.H.a W) (lad : α.L = π.H.L)
    (sc : IU4102.succ π.c₀ π.b₀) (rk : Ranks α π.H.a π.X ranks)
    (inside : ReductionIn s π (g := g) f ranks)
    (idx : Index π.b₀ e)
    (sys : System (inner p).omega π.b₀ π.H.L B Slots A d U P G)
    (sys' : System (inner p).omega π.b₀ π.H.L B' Slots A d U' Q J)
    (cut : CutBank π.c₀ π.b₀ H S B) (cut' : CutBank π.c₀ π.b₀ H S' B')
    (v : Readout (inner p).omega π.H.a π.b₀ π.H.L W B Slots P G
      π.X π.B π.edges π.labels R At N Z)
    (v' : Readout (inner p).omega π.H.a π.b₀ π.H.L W B' Slots Q J
      π.X π.B π.edges π.labels R' At' N' Z')
    (sq : Square P Q G J V₀ K) (pp : p₀ ∈ P) (qq : q₀ ∈ Q)
    {Extra : Test (inner p)} (extra : Schedule V₀ K Extra) :
    ∃ X Y r F V' D r' F' V'' E z t t' y y',
      DirectedFilter P G X ∧ p₀ ∈ X ∧ DirectedFilter Q J Y ∧ q₀ ∈ Y ∧
      Projects z X Y ∧ Hits z Extra ∧
      Run (inner p).omega π.H.a π.b₀ π.H.L W B Slots A U X r F V' D ∧
      Run (inner p).omega π.H.a π.b₀ π.H.L W B' Slots A U' Y r' F' V'' E ∧
      IU4101.Eval (inner p).omega π.B π.edges π.labels D t ∧
      (∀ n, n ∈ t ↔ n ∈ (inner p).omega ∧ ∃ q, q ∈ X ∧ IU4102.val Z n q) ∧
      IU4101.Eval (inner p).omega π.B π.edges π.labels E t' ∧
      (∀ n, n ∈ t' ↔ n ∈ (inner p).omega ∧ ∃ q, q ∈ Y ∧ IU4102.val Z' n q) ∧
      IU4102.val f D y ∧ IU4102.val f E y' ∧
      (IU4102.rel π.H.E π.c₀ y y' ↔ SameSamples F F' π.c₀) ∧
      (S = S' → IU4102.rel π.H.E π.c₀ y y') := by
  have ca := subOfLe π.H.ord π.level _ π.below
  have l := lay.cut ca sc
  rw [lad] at l
  have left := decisions (inner_zf p) sys.collapse.frame v.2.2.2
  have right := decisions (inner_zf p) sys'.collapse.frame v'.2.2.2
  obtain ⟨p₁,pq⟩ := pairExists (inner_zf p) p₀ q₀
  have raw := IU4101Rich.compared lay (inner_choice p) ca sc idx
    (show System (inner p).omega π.b₀ α.L B Slots A d U P G by rw [lad];exact sys)
    (show System (inner p).omega π.b₀ α.L B' Slots A d U' Q J by rw [lad];exact sys')
    (IU4101Rich.cut_common (inner_zf p) cut cut' sc) sq pp qq pq left right extra
  rw [lad] at raw
  obtain ⟨z,X,Y,r,F,V',D,r',F',V'',E,_,_,hit,pr,xf,px,hx,yf,qy,hy,u,u',pre,eq,both⟩ := raw
  obtain ⟨t,ev,read⟩ := u.evaluate sys l v xf ⟨p₀,px⟩ hx
  obtain ⟨t',ev',read'⟩ := u'.evaluate sys' l v' yf ⟨q₀,qy⟩ hy
  have dx := (π.raw D).mpr u.raw
  have ex := (π.raw E).mpr u'.raw
  obtain ⟨y,dy⟩ := total inside.1.1 dx
  obtain ⟨y',ey⟩ := total inside.1.1 ex
  have meet : IU4102.meet ranks π.b₀ D E ↔ PairAgree α π.H.a π.c₀ D E := by
    refine ⟨fun h => ((rk.2 _ _ _ ca).mp (h _ π.below)).2.2,?_⟩
    intro top i ii
    refine (rk.2 i D E (subOfLe π.H.ord π.level i ii)).mpr ⟨dx,ex,?_⟩
    rcases (sc i).mp ii with ic|e
    · exact pre i ic
    · exact e.symm ▸ top
  have result := (inside.2.1.2.2 D E y y' dy ey).symm.trans meet
  exact ⟨X,Y,r,F,V',D,r',F',V'',E,z,t,t',y,y',xf,px,yf,qy,pr,hit,u,u',ev,read,ev',read',
    dy,ey,result.trans eq,fun h => result.mpr (both S cut.top (h.symm ▸ cut'.top))⟩
#print axioms actual_pair
end IU4101Sync
