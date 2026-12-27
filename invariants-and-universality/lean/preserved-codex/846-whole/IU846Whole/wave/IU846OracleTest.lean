import IU846StopBound

/-! One open rectangle family per threshold. There is no input listing
total programs. The same test works for every oracle and every input. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (Coord D NN)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L n k e t x y s v r g a b J H i j : M} {z : d.ZF}

def detector (z : d.ZF) (H J n a : M) :=
  IU842.rel a (IU842.members H) (IU842.members H) ∧
    ∀ s v, ap a s v ↔ E s H ∧ E v H ∧ trigger z J n s v

theorem detectorForm (z : d.ZF) (H J : M) : IU842.D₂ (detector z H J) := by
  have : Nonempty M := ⟨d.z⟩
  tfm

theorem detectorExists (z : d.ZF) (H J n : M) : ∃! a, detector z H J n a := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,ra,ea⟩ := (zf842 z).relSet H H (trigger z J n) (by tfm)
  refine ⟨a,⟨ra,ea⟩,?_⟩
  rintro b ⟨rb,eb⟩
  exact graphExt z rb ra (fun _ _ => (eb _ _).trans (ea _ _).symm)

theorem detectorSection (h : d.Inputs K) (wh : spec H d.word)
    (sj : d.shift J) (nn : d.N n) (c : detector h.zf H J n a) (t x : M) :
    Data.rect a x t ↔ ∃ i, d.N i ∧ reached h.zf J n t x i := by
  constructor
  · rintro ⟨s,v,sv,sx,vt⟩
    obtain ⟨_,vh,i,k,ni,ki,fs,b⟩ := (c.2 _ _).mp sv
    exact ⟨i,ni,k,s,ki,fs,sx,v,(wh _).mp vh,vt,b⟩
  · rintro ⟨i,ni,k,s,ki,fs,sx,v,wv,vt,b⟩
    let N : NatI h.zf := ⟨n,nn⟩
    let I : NatI h.zf := ⟨i,ni⟩
    have nk : d.N k := (depth h sj N I ki).symm ▸ (N+I).next.nat
    exact ⟨s,v,(c.2 _ _).mpr ⟨(wh _).mpr ⟨k,nk,fn842.mp fs⟩,(wh _).mpr wv,
      i,k,ni,ki,fs,b⟩,sx,vt⟩

theorem oracleTest (h : d.Inputs K) (hl : d.fair L) :
    ∃ T, d.test L T ∧ (∀ x, E x d.C → oracleRow d T x) ∧
      ∃ J, d.shift J ∧ ∀ n a, ap T n a → ∀ t x,
        Data.rect a x t ↔ ∃ i, d.N i ∧ reached h.zf J n t x i := by
  obtain ⟨H,wh⟩ := wordSet h.zf
  obtain ⟨J,sj,_⟩ := budgets h hl
  have ty (n a : M) (_ : d.N n) (c : detector h.zf H J n a) : rel d.word d.word a := by
    intro p pa
    obtain ⟨s,t,sh,th,st⟩ := c.1 p pa
    exact ⟨s,t,(wh _).mp sh,(wh _).mp th,st⟩
  obtain ⟨T,ft,et⟩ := (zf842 h.zf).assign d.w (detector h.zf H J)
    (detectorForm h.zf H J) (rel d.word d.word) (fun n _ => detectorExists h.zf _ _ n) ty
  refine ⟨T,⟨fn842.mp ft,?_⟩,?_,J,sj,?_⟩
  · intro n a t na _ tc
    obtain ⟨nn,c⟩ := (et _ _).mp na
    change d.slot L n (fun x => Data.rect a x t)
    simp only [detectorSection h wh sj nn c]
    exact verticalBudget h hl sj nn tc
  · intro x xc t xt n a na _
    obtain ⟨nn,c⟩ := (et _ _).mp na
    obtain ⟨i,ni,ix⟩ := programFor h.zf xt
    let N : NatI h.zf := ⟨n,nn⟩
    let I : NatI h.zf := ⟨i,ni⟩
    obtain ⟨s,v,fs,wv,sx,vt,cert⟩ := prefixControl h ((binary822 h _).mp xt.2.1)
      xc ni ix (N+I).next.nat
    exact (detectorSection h wh sj nn c t x).mpr
      ⟨i,ni,_,s,hasDepth h sj N I,fn842.mpr fs,sx,v,wv,vt,cert⟩

  · intro n a na
    obtain ⟨nn,c⟩ := (et _ _).mp na
    exact detectorSection h wh sj nn c

end IU846.Machine
