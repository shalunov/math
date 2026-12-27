import IU846Joint

/-! A countable dense family of translations on the original binary tapes.
In each coordinate the mask of index i reads the one-bit in the unique
history of index i, with value zero where no such bit exists. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846.Dense
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K x y r n s t g i k a b : M}

def mask (d : Data M) (g i j : M) :=
  ∃ w, IU842.G g w i ∧ IU842.G w j d.o

def flipAt (d : Data M) (g i x y n : M) :=
  ∀ j, IU842.e j n → (IU842.G x j d.o ↔ (IU842.G y j d.o ↔ ¬ mask d g i j))

theorem bitTape (h : d.Inputs K) (P : M → Prop) (defP : IU842.D₁ P) :
    ∃ y, E y d.C ∧ ∀ j, d.N j → (ap y j d.o ↔ P j) := by
  obtain ⟨A,ea⟩ := (zf842 h.zf).sep d.w P defP
  obtain ⟨y,⟨_,yc,ey⟩,_⟩ := toChar h (a := A) (fun _ e => ((ea _).mp e).1)
  exact ⟨y,yc,fun j nj => (ey j nj).trans ((ea j).trans (and_iff_right nj))⟩

theorem xorTape (h : d.Inputs K) (g i y : M) :
    ∃ x, E x d.C ∧ flipAt d g i x y d.w := by
  have : Nonempty M := ⟨d.z⟩
  exact bitTape h (fun j => IU842.G y j d.o ↔ ¬ mask d g i j) (by fm)

theorem flipAt.symm (p : flipAt d g i x y n) : flipAt d g i y x n := by
  intro j jn
  have q := p j jn
  by_cases a : mask d g i j <;> simp only [a,not_true_eq_false,not_false_eq_true,
    iff_false,iff_true] at q ⊢
  · exact (not_iff_comm.mp q.symm).symm
  · exact q.symm

theorem bitOfWord (h : d.Inputs K) (cx : E x d.C)
    (fs : fn (el n) (el d.b) s) (sx : sub s x) (jn : E i n) :
    ap s i d.o ↔ ap x i d.o := by
  obtain ⟨v,⟨_,sv⟩,_⟩ := fs.2 i jn
  exact ⟨apSub sx,fun xo => apUnique ((h.cantor _).mp cx) (apSub sx sv) xo ▸ sv⟩

theorem denseMasks (h : d.Inputs K) (ig : IU842.inj g (IU842.hist d.w) (IU842.N d.w))
    (rc : E r d.C) (nn : d.N n) :
    ∃ i y, d.N i ∧ E y d.C ∧ flipAt d g i x y d.w ∧
      IU822Internal.DiagProb.agrees y r n := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨z,zc,ez⟩ := bitTape h (fun j => ¬(IU842.G r j d.o ↔ IU842.G x j d.o)) (by fm)
  obtain ⟨w,fw,wz⟩ := wordPrefix h zc nn
  obtain ⟨m,wm,_⟩ := ig.1.2 w (wordHist h.zf ⟨n,nn,fw⟩)
  obtain ⟨y,yc,p⟩ := xorTape h g m x
  refine ⟨m,y,ig.1.typed wm |>.2,yc,p.symm,?_⟩
  unfold IU822Internal.DiagProb.agrees
  simp only [memDef,app822]
  intro j jn
  have nj := natSub h.zf nn j jn
  have code : mask d g m j ↔ ap w j d.o := by
    refine ⟨?_,fun e => ⟨w,wm,e⟩⟩
    rintro ⟨v,vm,vo⟩
    exact ig.2 v w m vm wm ▸ vo
  apply sameBit h yc rc nj
  refine (p j nj).trans ?_
  have e : mask d g m j ↔ ¬ (ap r j d.o ↔ ap x j d.o) :=
    code.trans ((bitOfWord h zc fw wz jn).trans (ez j nj))
  change (ap x j d.o ↔ ¬ mask d g m j) ↔ ap r j d.o
  rw [e,not_not]
  by_cases u : ap x j d.o <;> simp [u]

end IU846.Dense
