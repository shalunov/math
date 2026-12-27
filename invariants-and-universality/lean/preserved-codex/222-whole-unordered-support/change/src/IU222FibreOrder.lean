import IU222AllScales
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M}
    {T U : N M → Real M → Prop} {i j w a b c d : N M} {r : Real M}

def ReversedCut (P : Real M → Prop) (X Y : Real M → Real M) (T U : N M → Real M → Prop)
    (i j w a b c : N M) (r : Real M) :=
  History P X w r ∧ c < a ∧ Prob P X Y T i w a b r ∧ ¬Prob P X Y U j w c b r ∧
    ∀ s, History P X w s → Y s = Y r → T i s → U j s

theorem reversedD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (u : ChoiceDef M U) {i j w a b c : Γ → N M} {r : Γ → Real M}
    (h : Num A i) (k : Num A j) (l : Num A w) (m : Num A a) (n : Num A b)
    (o : Num A c) (q : RV A r) :
    D A (fun z => ReversedCut P X Y T U (i z) (j z) (w z) (a z) (b z) (c z) (r z)) := by
  let s := RV.view (V.last A)
  exact (histD p x l q).and ((o.lt m).and ((aboveD p x y t h l m n (y q)).and
    ((aboveD p x y u k l o n (y q)).neg.and (allR ((histD p x l.up s).imp
      ((real_eq_d (y s) (y q.up)).imp ((t h.up s).imp (u k.up s))))))))

theorem reversed_null (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (u : ChoiceDef M U) (i j w a b c : N M) :
    Vanishes (ReversedCut P X Y T U i j w a b c) := by
  let B := ReversedCut P X Y T U i j w a b c
  have q : Region M B := fun v => reversedD p x y t u (Num.const _) (Num.const _)
    (Num.const _) (Num.const _) (Num.const _) (Num.const _) v
  have m : MeasuredBy (History P X w) Y B := by
    refine ⟨fun _ => And.left,fun r s v l e => ?_⟩
    simp only [B,ReversedCut,Prob,v,l,e]
  have g := posterior_lower ad p x y t q m (i:=i) (a:=a) (b:=b) (fun _ v => v.2.2.1)
  have h := posterior_upper ad p x y u q m (i:=j) (a:=c) (b:=b) (fun _ v => v.2.2.2.1)
  have z : Region M (fun s => B s ∧ T i s) := fun r => (q r).and (t (Num.const _) r)
  have v := mass_restrict (P:=fun s => B s ∧ T i s) z (fun r => (q r).and (u (Num.const _) r))
    (fun r e => ⟨e.1,e.1.2.2.2.2 r e.1.1 rfl e.2⟩) h
  by_cases e : ∃ r, B r
  · obtain ⟨r,k⟩ := e
    exact squeeze_null q z g v (by rw [wt_comm a]; exact wt_strict (above_den k.2.2.1) k.2.1)
  exact vacuous_null (fun r h => e ⟨r,h⟩)

def FibreOrder (P : Real M → Prop) (X Y : Real M → Real M) (T U : N M → Real M → Prop)
    (r : Real M) := ∀ i j w a b c, ¬ReversedCut P X Y T U i j w a b c r

theorem fibre_order (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (u : ChoiceDef M U) : AE M (FibreOrder P X Y T U) := by
  let F := fun z => ReversedCut P X Y T U (lo (lo z)) (hi (lo z)) (lo (lo (hi z)))
    (hi (lo (hi z))) (lo (hi (hi z))) (hi (hi (hi z)))
  have f : ChoiceDef M F := fun g v =>
    reversedD p x y t u g.lo.lo g.lo.hi g.hi.lo.lo g.hi.lo.hi g.hi.hi.lo g.hi.hi.hi v
  have b : AE M (fun r => ∀ z, ¬F z r) := by
    apply (raw_law ad (fun v => D.allN (f (Num.norm (V.last _)) v.up).neg)).mpr
    intro k
    apply (thin_sum ad f (k:=k) (fun _ => reversed_null ad p x y t u _ _ _ _ _ _ _)).sub
    intro r h
    obtain ⟨i,e⟩ := not_forall.mp h
    exact ⟨i,not_not.mp e⟩
  apply b.imp
  intro r l i j w a b c
  simpa only [F,lo_cp,hi_cp] using l (cp (cp i j) (cp (cp w a) (cp b c)))

end IU222FO.Decode
