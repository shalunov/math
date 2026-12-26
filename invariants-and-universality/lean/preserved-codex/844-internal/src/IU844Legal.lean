import IU844Offers

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c coin n a X Y : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500

theorem ZF.constant (zf : ZF M) (X y : M) :
    ∃ f, Graph f X ∧ ∀ i k, App f i k ↔ i ∈ᵐ X ∧ k = y := by
  have d : Internal₂ (fun _ k => k = y) := by
    intro α x z _ hz
    exact FO.eq hz (FO.const y)
  exact zf.graphOf _ X d fun _ _ => ⟨y,rfl,fun _ h => h⟩

theorem ZF.equipSelf (zf : ZF M) (X : M) : Equip X X := by
  have d : Internal₂ (fun i k : M => i = k) := fun hi hk => FO.eq hi hk
  obtain ⟨f,hf,r⟩ := zf.graphOf _ X d fun i _ => ⟨i,rfl,fun _ h => h.symm⟩
  exact ⟨f,⟨⟨hf,fun i k hi app => ((r i k).1 app).2 ▸ hi⟩,
    fun k hk => ⟨k,hk,(r k k).2 ⟨hk,rfl⟩⟩⟩,
    fun i j k hi hj => ((r i k).1 hi).2.trans ((r j k).1 hj).2.symm⟩

theorem ZF.fullClopen (zf : ZF M) (hw : Omega w) (c : M) : Clopen w c c := by
  obtain ⟨z,_,hzw⟩ := hw.1.1
  obtain ⟨s,hs⟩ := zf.diff c c
  exact ⟨⟨.refl _,fun _ _ => ⟨z,hzw,fun _ h _ => h⟩⟩,s,hs,
    (fun x hx => ((hs x).1 hx).1),
    (fun x hx => absurd ((hs x).1 hx).1 ((hs x).1 hx).2)⟩

theorem Fair.legal (hf : Fair w c coin) (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w) :
    ∃ L, Legal w c n L := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨o,so,ow⟩ := hw.1.2 z zw
  obtain ⟨bits,sb,_⟩ := hw.1.2 o ow
  obtain ⟨_,⟨i,j,si,sj,d,dw,pow,_⟩,_⟩ := hf.eps zf hw hn
  obtain ⟨f,g,r⟩ := zf.constant o c
  have fs : FuncSpace z bits o := by
    intro s
    constructor
    · intro h
      have sz := ((so s).1 h).elim (fun k => absurd k (hz _)) id
      subst s
      exact ⟨⟨fun x hx => absurd hx (hz _),fun x hx => absurd hx (hz _)⟩,
        fun _ _ h => absurd h (hz _)⟩
    · intro ms
      have es : EmptySet s := by
        intro p hp
        obtain ⟨x,_,hx,_⟩ := ms.1.1 p hp
        exact hz x hx
      exact (so s).2 (.inr (zf.emptyUnique es hz))
  refine ⟨f,i,j,d,z,bits,o,o,si,sj,dw,pow,zw,⟨z,o,hz,so,sb⟩,fs,ow,zf.equipSelf _,g,?_,?_⟩
  · intro s U app
    obtain rfl := ((r s U).1 app).2
    exact zf.fullClopen hw _
  · intro t ht
    have prod : Product d z z := by
      intro p
      exact ⟨fun h => absurd h (hz _),fun ⟨_,y,_,hy,_⟩ => absurd hy (hz y)⟩
    refine ⟨z,z,z,?_,zw,emptyEquip hz hz,⟨z,prod,emptyEquip hz hz⟩,so.mem⟩
    intro s
    refine ⟨fun h => absurd h (hz _),?_⟩
    rintro ⟨_,U,app,nt⟩
    exact absurd (((r s U).1 app).2.symm ▸ ht) nt

namespace FO
variable {α : Type} {x y z a : (α → M) → M}

theorem fspace (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => FuncSpace (x v) (y v) (z v)) := by
  unfold FuncSpace
  repeat' first | apply FO.maps | in_step

theorem two (hx : TermD x) : PredD (fun v => Two (x v)) := by
  unfold Two EmptySet
  repeat' first | apply FO.succ | in_step

theorem expTwo (hx : TermD x) (hy : TermD y) :
    PredD (fun v => NExpTwo (x v) (y v)) := by
  unfold NExpTwo Power Sub
  repeat' first | apply FO.equip | in_step

theorem mul (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => NMul (x v) (y v) (z v)) := by
  unfold NMul Product
  repeat' first | apply FO.equip | in_step

theorem clopen (w c : M) (hx : TermD x) : PredD (fun v => Clopen w c (x v)) := by
  unfold Clopen Diff
  repeat' first | apply FO.openSet | in_step

theorem missWords (hx : TermD x) (hy : TermD y) (hz : TermD z) (ha : TermD a) :
    PredD (fun v => MissWords (x v) (y v) (z v) (a v)) := by
  unfold MissWords
  inside

theorem legal (w c : M) : Internal₂ (Legal w c) := by
  intro α n L hn hl
  unfold Legal
  have hn₇ := FO.lift (FO.lift (FO.lift₅ hn))
  have hl₇ := FO.lift (FO.lift (FO.lift₅ hl))
  have hl₉ := FO.lift (FO.lift hl₇)
  have hl₁₁ := FO.lift (FO.lift hl₉)
  repeat' first | apply FO.missWords | apply FO.two | apply FO.fspace | apply FO.clopen
                | apply FO.mul | apply FO.expTwo | apply FO.equip | apply FO.graph
                | apply FO.succ | in_step
end FO

end IU844
