import IU631Transport
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
variable (I : Iso M Z)
variable {κ : Ordinal.{0}} {b : Tag κ → ℕ} {w : U}
variable (h : κ.toZFSet ∈ L)


theorem ordTransport (x : Fin 3 → Pair L κ) :
    I.out (ord3 M (I.code h (x 0)) (I.code h (x 1)) (I.code h (x 2))) =
      IU631.graph (X Z h) x := by
  let f := fun i : Fin 3 => M.ordered (liftN (M:=M) i.val).v (I.code h (x i))
  have e (i) : I.out (f i) = ZFSet.pair (nat i.val) ((X Z h).c (x i)) := by
    unfold f
    rw [I.ordered,I.lift,I.codeOut]
  change I.out (triple M (f 0) (f 1) (f 2)) = _
  ext t
  rw [IU631.graph,ZFSet.mem_range]
  constructor
  · intro u
    obtain ⟨y,rfl,hy⟩ := I.onto u
    rcases (tripleMem _ _ _ _ _).mp hy with rfl|rfl|rfl
    · exact ⟨0,(e _).symm⟩
    · exact ⟨1,(e _).symm⟩
    · exact ⟨2,(e _).symm⟩
  · rintro ⟨i,rfl⟩
    rw [← e,← I.elem,tripleMem]
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem edgeIn (hw : w ∈ L) (x : Fin 3 → Pair L κ) (z : Real M) (a : Tag κ)
    (e : IU631.edge w (IU631.graph (X Z h) x) ((X Z h).c (q (I.projectReal z),a))) :
    Hit M (I.inn hw) z (I.code h (x 0)) (I.code h (x 1)) (I.code h (x 2)) (I.tag h a) := by
  rw [Hit,I.coord,I.elem,I.ordered,I.ordTransport,I.codeOut,I.back]
  exact e

theorem functional (hw : IU631.Witness (X Z h) 3 (IU631.graph (X Z h)) w) :
    Functional M (I.inn hw.1.mem) := by
  intro i y z hy hz
  rw [I.elem,I.ordered,I.back] at hy hz
  obtain ⟨x,a,hx,e⟩ := hw.1.exactDomain _ hy
  obtain ⟨t,c,_,g⟩ := hw.1.exactDomain _ hz
  obtain ⟨u,v⟩ := ZFSet.pair_injective e
  obtain ⟨r,s⟩ := ZFSet.pair_injective g
  have xt : x = t := by
    funext j
    apply IU631.xi Z h
    apply (IU631.atGraph (f:=x) (i:=j)).mp
    rw [u,← r]
    exact IU631.atGraph.mpr rfl
  subst t
  have ac : a = c := hw.1.single hx (by rw [IU631.edge,u,v]; exact hy)
    (by rw [IU631.edge,u,s]; exact hz)
  exact I.inj (v.symm.trans ((congrArg _ ac).trans s))

theorem tagOf {x : Pair L κ} {u : M.obj} {a : Real M}
    (eq : I.code h x = M.ordered (cls a) u) : u = I.tag h x.2 := by
  apply I.inj
  rw [I.tagOut]
  have e := congrArg I.out eq
  rw [I.codeOut,I.ordered] at e
  exact (ZFSet.pair_injective e).2.symm

include I in
theorem liftInj : Function.Injective (liftN (M:=M)) := by
  intro i j e
  exact IU1082.nat_injective (by rw [← I.lift,← I.lift,e])

theorem restrict {B E W A : M.obj} {z : Real M}
    (blocks : ∀ a, block M B (I.tag h a) = liftN (b a))
    (only : Confined M (I.inn h) B W E A z)
    (t : Fin 3 → Pair L κ) (inj : Function.Injective t)
    (sub : ∀ i, M.mem (I.code h (t i)) A) (γ : Tag κ)
    (hit : Hit M W z (I.code h (t 0)) (I.code h (t 1)) (I.code h (t 2)) (I.tag h γ)) :
    (∀ i, Retained M (I.inn h) E (I.tag h (t i).2)) ∧
    ∀ i, b (t i).2 = b (t 0).2 := by
  have ne := (I.codeInj h).comp inj
  obtain ⟨a,c,d,ha,hc,hd,ac,ad,x,y,v,hx,hy,hv⟩ := only _ _ _ _ (sub 0) (sub 1) (sub 2)
    (ne.ne (by decide : (0 : Fin 3) ≠ 1)) (ne.ne (by decide : (0 : Fin 3) ≠ 2))
    (ne.ne (by decide : (1 : Fin 3) ≠ 2)) ((I.tags _ _).mpr ⟨γ,rfl⟩) hit
  have ea := I.tagOf h hx
  have ec := I.tagOf h hy
  have ed := I.tagOf h hv
  subst a c d
  rw [blocks,blocks] at ac ad
  constructor
  · intro i
    fin_cases i
    · exact ha
    · exact hc
    · exact hd
  · intro i
    fin_cases i
    · rfl
    · exact I.liftInj ac.symm
    · exact I.liftInj ad.symm

end Iso
end IU631FO
