import IU846Xor

/-! Each finite mask gives one internal sequence of rectangles. The section
at each oracle is exactly a cylinder of the required length. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846.Dense
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L x y r n s t g i k a b T H : M}

def permitted (d : Data M) (g i n s t : M) :=
  ∀ x y, IU842.e x d.C → IU842.e y d.C → IU842.sub s x → IU842.sub t y →
    flipAt d g i x y n

def level (d : Data M) (H g i n a : M) :=
  IU842.rel a (IU842.members H) (IU842.members H) ∧
    ∀ s t, IU842.G a s t ↔ IU842.e s H ∧ IU842.e t H ∧ permitted d g i n s t

theorem levelExists (h : d.Inputs K) (H g i n : M) : ∃! a, level d H g i n a := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa,ea⟩ := (zf842 h.zf).relSet H H (permitted d g i n) (by fm)
  refine ⟨a,⟨fa,ea⟩,?_⟩
  rintro b ⟨fb,eb⟩
  exact graphExt h.zf fb fa (fun _ _ => (eb _ _).trans (ea _ _).symm)

theorem levelRect (h : d.Inputs K) (wh : spec H d.word) (nn : d.N n)
    (la : level d H g i n a) (xc : E x d.C) (yc : E y d.C) :
    Data.rect a x y ↔ flipAt d g i x y n := by
  constructor
  · rintro ⟨s,t,st,sx,ty⟩
    exact ((la.2 _ _).mp st).2.2 x y xc yc sx ty
  · intro p
    obtain ⟨s,fs,sx⟩ := wordPrefix h xc nn
    obtain ⟨t,ft,ty⟩ := wordPrefix h yc nn
    refine ⟨s,t,(la.2 _ _).mpr ⟨(wh _).mpr ⟨n,nn,fs⟩,(wh _).mpr ⟨n,nn,ft⟩,?_⟩,sx,ty⟩
    intro u v uc vc su tv j jn
    have ux := (bitOfWord h uc fs su jn).symm.trans (bitOfWord h xc fs sx jn)
    have vy := (bitOfWord h vc ft tv jn).symm.trans (bitOfWord h yc ft ty jn)
    exact ux.trans ((p j jn).trans (iff_congr vy.symm Iff.rfl))

theorem xorCylinder (h : d.Inputs K) (nn : d.N n)
    (p : flipAt d g i r y d.w) (rc : E r d.C)
    (fs : fn (el n) (el d.b) s) (sr : sub s r) (xc : E x d.C) :
    flipAt d g i x y n ↔ sub s x := by
  rw [prefixAgrees h rc fs sr xc]
  unfold IU822Internal.DiagProb.agrees
  simp only [memDef,app822]
  refine ⟨fun a j jn => sameBit h xc rc (natSub h.zf nn _ jn)
    ((a j jn).trans (p j (natSub h.zf nn _ jn)).symm),?_⟩
  exact fun e j jn => (e j jn d.o).trans (p j (natSub h.zf nn _ jn))

theorem levelSlot (h : d.Inputs K) (hl : d.fair L) (wh : spec H d.word)
    (nn : d.N n) (la : level d H g i n a) (yc : E y d.C) :
    d.slot L n (fun x => Data.rect a x y) := by
  obtain ⟨r,rc,p⟩ := xorTape h g i y
  obtain ⟨s,fs,sr⟩ := wordPrefix h rc nn
  obtain ⟨B,v,bs,bv,ev⟩ := hl.2 n s nn fs
  refine ⟨v,v,⟨B,?_,bv⟩,ev,Data.num_le_refl ev.1⟩
  intro x
  apply (bs x).trans
  exact and_congr_right fun xc =>
    ((levelRect h wh nn la xc yc).trans (xorCylinder h nn p rc fs sr xc)).symm

end IU846.Dense
