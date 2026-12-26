import IU841Level
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}

def Fiber (P p t Z y A : M) := ∀ s, IU842.e s A ↔ IU842.e s P ∧
  ∃ w, IU842.e w Z ∧ IU842.G p w s ∧ IU842.G t w y

def Thick (P p t U y i A : M) := ∀ s, IU842.e s A ↔ IU842.e s P ∧
  ∀ w r, IU842.G p w s → IU842.G t w r → IU842.agrees i y r → IU842.e w U

theorem fiberExists (z : d.ZF) (P p t Z y : M) : ∃ A, Fiber P p t Z y A := by
  have : Nonempty M := ⟨d.z⟩
  exact (zf842 z).sep P (fun s =>
    ∃ w, IU842.e w Z ∧ IU842.G p w s ∧ IU842.G t w y) (by fm)

theorem thickExists (z : d.ZF) (P p t U y i : M) : ∃ A, Thick P p t U y i A := by
  have : Nonempty M := ⟨d.z⟩
  exact (zf842 z).sep P (fun s =>
    ∀ w r, IU842.G p w s → IU842.G t w r → IU842.agrees i y r → IU842.e w U) (by fm)

theorem thickMono (z : d.ZF) {i j : M} (nj : d.N j) (ij : E i j)
    (a : Thick P p t U y i A) (b : Thick P p t U y j B) : sub A B := by
  intro s sa
  obtain ⟨sp,u⟩ := (a s).mp sa
  exact (b s).mpr ⟨sp,fun w r ws wr v =>
    u w r ws wr (v.restrict ((zf842 z).transNat nj _ ij))⟩

theorem pairedAgree {z : d.ZF} (c : Paired z P p t) {w v : M} {i : NatI z}
    (ws : ap p w s) (wy : ap t w y) (vs : ap p v s) (vr : ap t v r)
    (e : IU842.agrees i.val y r) : IU842.agrees i.val w v := by
  intro j ji
  obtain ⟨k,l,add,hj⟩ := position z (natSub z i.nat _ ji)
  let m : NatI z := ⟨k,add.1⟩
  rw [addUnique z add (addVal z m m)] at hj
  rcases hj with rfl|sj
  · exact (c.evenBit _ _ ws m).symm.trans (c.evenBit _ _ vs m)
  · rw [z.unique sj (m+m).step] at ji ⊢
    have mi : m < i := lt_of_le_of_lt
      ((le_add_of_nonneg_right (NN.nonneg m)).trans (NN.nextGt _).le) ji
    exact (c.oddBit _ _ wy m).symm.trans ((e _ mi).trans (c.oddBit _ _ vr m))

theorem openSection (c : Paired h.zf P p t) (lm : IU842.law d.z d.w (allY P) m)
    {Z : M} (zu : sub Z U) (ou : IU842.opens d.w P U)
    (fy : Fiber P p t Z y A) (e : Money h.zf) (gt : e < mass (zf842 h.zf) m A) :
    ∃ i : NatI h.zf, ∃ B, Thick P p t U y i.val B ∧ e < mass (zf842 h.zf) m B := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨f,ff,ef⟩ := z.assign d.w (Thick P p t U y) (by fm) (allY P) (by
    intro i _
    obtain ⟨B,b⟩ := thickExists h.zf P p t U y i
    exact ⟨B,b,fun _ a => z.ext fun s => (a s).trans (b s).symm⟩)
    (fun _ _ _ a _ e => ((a _).mp e).1)
  obtain ⟨D,dp,un⟩ := (z.fullField P).unions f ff
  have ad : sub A D := by
    intro s sa
    obtain ⟨sp,w,wz,ws,wy⟩ := (fy s).mp sa
    obtain ⟨i,ni,small⟩ := ou.2 w (zu _ wz)
    obtain ⟨B,ib⟩ := ff.val ni
    refine (un _).mpr ⟨i,B,ni,ib,(((ef _ _).mp ib).2 _).mpr ⟨sp,?_⟩⟩
    intro v r vs vr a
    exact small _ (apTyped c.left.1 vs).1 (pairedAgree (i := ⟨i,ni⟩) c ws wy vs vr a)
  have grow : IU842.growing f := fun _ _ _ _ ij ia jb =>
    thickMono h.zf (ff.typed jb).1 ij ((ef _ _).mp ia).2 ((ef _ _).mp jb).2
  by_contra no
  apply gt.not_ge
  apply le_trans (z.massMono lm ad dp)
  apply z.limitLe lm ff un grow dp
  intro i b ib
  exact le_of_not_gt (fun lt => no ⟨⟨i,(ff.typed ib).1⟩,b,((ef _ _).mp ib).2,lt⟩)

def Heavy (P p t m Z e B : M) := ∀ y, IU842.e y B ↔ IU842.e y P ∧
  ∃ A r, Fiber P p t Z y A ∧ IU842.G m A r ∧ ¬IU842.sub r e

def Large (P p t m U e i B : M) := ∀ y, IU842.e y B ↔ IU842.e y P ∧
  ∃ A r, Thick P p t U y i A ∧ IU842.G m A r ∧ ¬IU842.sub r e

theorem largeSeq (z : d.ZF) (P p t m U e : M) :
    ∃ f, IU842.fn f (IU842.N d.w) (allY P) ∧
      ∀ i B, ap f i B → Large P p t m U e i B := by
  have : Nonempty M := ⟨d.z⟩
  have zz := zf842 z
  obtain ⟨f,ff,ef⟩ := zz.assign d.w (Large P p t m U e) (by fm) (allY P) (by
    intro i _
    obtain ⟨B,b⟩ := zz.sep P (fun y =>
      ∃ A r, Thick P p t U y i A ∧ IU842.G m A r ∧ ¬IU842.sub r e) (by fm)
    exact ⟨B,b,fun _ a => zz.ext fun s => (a s).trans (b s).symm⟩)
    (fun _ _ _ a _ e => ((a _).mp e).1)
  exact ⟨f,ff,fun _ _ q => ((ef _ _).mp q).2⟩
end
end IU841.Link
