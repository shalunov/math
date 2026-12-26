import IU633Baire
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {G Q : M.obj}
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

def box (G : M.obj) (n s t : N M) := ∀ a b, Bin a → Bin b → Pre s a → Pre t b → Hit G n (cp a b)
def DensePairs (M : Model.{u}) (G : M.obj) :=
  M.sub G M.omega ∧ ∀ n s t : N M, Bin s → Bin t →
    ∃ a b, Bin a ∧ Bin b ∧ Pre s a ∧ Pre t b ∧ box G n a b
def PassPair (G : M.obj) (x y : Real M) :=
  ∀ n, ∃ j k, Hit G n (cp (tab j (bit x)) (tab k (bit y)))

theorem turn (d : DensePairs M G) :
    ∃ H, DensePairs M H ∧ ∀ x y : Real M, PassPair H x y → PassPair G y x := by
  obtain ⟨H,h⟩ := sep (M:=M) M.omega (p:=fun z =>
    let i := asN M z
    Hit G (lo i) (cp (hi (hi i)) (lo (hi i)))) (by unfold Hit; fw)
  have test (n s t : N M) : Hit H n (cp s t) ↔ Hit G n (cp t s) := by
    unfold Hit; rw [h,and_iff_right (cp n (cp s t)).ok]
    simp only [asN_v,lo_cp,hi_cp,Hit]
  refine ⟨H,⟨fun _ hz => ((h _).mp hz).1,?_⟩,?_⟩
  · intro n s t hs ht
    obtain ⟨a,b,u,v,l,r,w⟩ := d.2 n t s ht hs
    exact ⟨b,a,v,u,r,l,fun i j hi hj e f => (test _ _ _).mpr (w _ _ hj hi f e)⟩
  · intro x y p n
    obtain ⟨j,k,v⟩ := p n
    exact ⟨k,j,(test _ _ _).mp v⟩

theorem sections (d : DensePairs M G) :
    ∃ H, DenseCode M H ∧ ∀ x : Real M, passes H x →
      ∃ F, DenseCode M F ∧ ∀ y : Real M, passes F y → PassPair G x y := by
  let P (n s : N M) := Bin (hi n) →
    ∃ t, Bin t ∧ Pre (hi n) t ∧ box G (lo n) s t
  obtain ⟨H,h⟩ := sep (M:=M) M.omega
    (p:=fun z => P (lo (asN M z)) (hi (asN M z))) (by unfold P box Bin Pre Hit; fw)
  have test (n s : N M) : Hit H n s ↔ P n s := by
    unfold Hit; rw [h,and_iff_right (cp n s).ok,asN_v,lo_cp,hi_cp]
  refine ⟨H,⟨fun _ hz => ((h _).mp hz).1,?_⟩,?_⟩
  · intro n s hs
    by_cases v : Bin (hi n)
    · obtain ⟨a,b,u,w,l,r,z⟩ := d.2 (lo n) s (hi n) hs v
      exact ⟨a,u,l,fun c _ e => (test n c).mpr fun _ =>
        ⟨b,w,r,fun i j hi hj p q => z i j hi hj (e.trans p) q⟩⟩
    · exact ⟨s,hs,.refl _,fun _ _ _ => (test _ _).mpr fun b => (v b).elim⟩
  intro x hx
  let T (n t : N M) := ∃ j, Hit G n (cp (tab j (bit x)) t)
  obtain ⟨F,hF⟩ := sep (M:=M) M.omega
    (p:=fun z => T (lo (asN M z)) (hi (asN M z))) (by
      unfold T Hit
      apply D.exN
      apply V.mem _ (V.const _)
      apply Num.v
      apply Num.cp; · fw
      apply Num.cp
      · exact Num.tab (Num.norm (V.last _)) (FnV.fixed (bitIn x))
      · fw)
  have spec (n s : N M) : Hit F n s ↔ T n s := by
    unfold Hit; rw [hF,and_iff_right (cp n s).ok,asN_v,lo_cp,hi_cp]
  refine ⟨F,⟨fun _ hz => ((hF _).mp hz).1,?_⟩,?_⟩
  · intro n t ht
    obtain ⟨j,u⟩ := hx (cp n t)
    have a := (test _ _).mp u
    unfold P at a
    rw [lo_cp,hi_cp] at a
    obtain ⟨b,hb,l,z⟩ := a ht
    exact ⟨b,hb,l,fun v hv e =>
      (spec _ _).mpr ⟨j,z _ _ (binTab x j) hv (.refl _) e⟩⟩
  · intro y hy n
    obtain ⟨k,v⟩ := hy n
    obtain ⟨j,t⟩ := (spec _ _).mp v
    exact ⟨j,k,t⟩

end IU633FO
