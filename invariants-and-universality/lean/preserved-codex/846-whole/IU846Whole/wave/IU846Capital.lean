import IU846OracleTest

/-! An auxiliary binary tape realizes the dyadic weights by its first one.
The conditional mass of an output prefix is the fair mass of the internal
set of tickets paying that prefix. This also realizes its lower sums on
arbitrary initial segments of the model's omega. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (NN Mass mass allY)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L m t s v n r A B C x y i j : M} {z : d.ZF}

def ticket (d : Data M) (x i : M) :=
  ap x i d.o ∧ ∀ j, E j i → ¬ ap x j d.o

def reserve (z : d.ZF) (t s n B : M) :=
  spec B (fun x => E x d.C ∧ ∃ i, E i n ∧ ticket d x i ∧ paid z t i s)

theorem reserveExists (z : d.ZF) (t s n : M) : ∃! A, reserve z t s n A := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨A,e⟩ := (zf842 z).sep d.C
    (fun x => ∃ i, E i n ∧ ticket d x i ∧ paid z t i s) (by tfm)
  exact ⟨A,e,fun _ b => z.unique b e⟩

theorem reserve.domain (a : reserve z t s n A) : sub A d.C :=
  fun _ e => ((a _).mp e).1

theorem reserve.more (a : reserve z t s n A) (b : reserve z t s r B)
    (nr : sub n r) : sub A B := by
  intro u ua
  obtain ⟨uc,i,ni,q,p⟩ := (a _).mp ua
  exact (b _).mpr ⟨uc,i,nr _ ni,q,p⟩

theorem paid.shorten (p : paid z t i s) (vs : IU841.sub v s) : paid z t i v := by
  obtain ⟨r,wr,rt,⟨u,f,uc,ru,tr,sf⟩,cert⟩ := p
  exact ⟨r,wr,rt,⟨u,f,uc,ru,tr,subTrans vs sf⟩,fun _ hc a _ _ e =>
    cert _ hc a _ _ (apSub vs e)⟩

theorem reserve.down (a : reserve z t s n A) (b : reserve z t v n B)
    (vs : sub v s) : sub A B := by
  intro u ua
  obtain ⟨uc,i,ni,q,p⟩ := (a _).mp ua
  exact (b _).mpr ⟨uc,i,ni,q,p.shorten vs⟩

theorem totalBudget (z : d.ZF) (pm : IU842.prob d.z d.w (allY d.C) d.C m)
    (a : reserve z t s n A) : mass (zf842 z) m A ≤ 1 :=
  ((zf842 z).massMono pm.1 a.domain (subRefl _)).trans ((zf842 z).massOne pm).le

theorem children (h : d.Inputs K) (tc : E t d.C)
    (lm : IU842.law d.z d.w (allY d.C) m) (nw : sub n d.w)
    (a : reserve h.zf t s n A) (b : reserve h.zf t v n B)
    (c : reserve h.zf t r n C) (sv : sub s v) (sr : sub s r)
    (left : ap v j d.z) (right : ap r j d.o) :
    mass (zf842 h.zf) m B + mass (zf842 h.zf) m C ≤ mass (zf842 h.zf) m A := by
  have z := zf842 h.zf
  have dis (u : M) (ub : E u B) (uc : E u C) : False := by
    obtain ⟨_,k,nk,tk,pk⟩ := (b _).mp ub
    obtain ⟨_,l,nl,tl,pl⟩ := (c _).mp uc
    rcases z.tri (nw _ nk) (nw _ nl) with lt|rfl|gt
    · exact tl.2 _ lt tk.1
    · exact diff h.zf (paid.agree h tc pk pl _ _ _ left right)
    · exact tk.2 _ gt tl.1
  obtain ⟨U,uy,eu⟩ := z.fieldUnion (z.fullField d.C) b.domain c.domain
  rw [z.massSplit lm b.domain c.domain uy dis eu]
  exact z.massMono lm (fun _ e => ((eu _).mp e).elim (b.down a sv _) (c.down a sr _))
    a.domain

theorem lowerApprox (z : d.ZF) (lm : IU842.law d.z d.w (allY d.C) m)
    (a : reserve z t s d.w A) :
    ∃ F, IU842.fn F (IU842.N d.w) (allY d.C) ∧
      (∀ i B, ap F i B ↔ d.N i ∧ reserve z t s i B) ∧
      IU842.growing F ∧ IU842.unionSeq d.w F A ∧
      ∀ v : Money z, mass (zf842 z) m A ≤ v ↔
        ∀ i B, ap F i B → mass (zf842 z) m B ≤ v := by
  have : Nonempty M := ⟨d.z⟩
  have h := zf842 z
  obtain ⟨F,fF,eF⟩ := h.assign d.w (reserve z t s) (by tfm) (allY d.C)
    (fun _ _ => reserveExists z _ _ _) (fun _ _ _ b => b.domain)
  have gr : IU842.growing F := by
    intro i j B C ij ib jc
    obtain ⟨nj,c⟩ := (eF _ _).mp jc
    exact reserve.more ((eF _ _).mp ib).2 c (h.transNat nj _ ij)
  have un : IU842.unionSeq d.w F A := by
    intro u
    constructor
    · intro ua
      obtain ⟨uc,i,ni,ti,p⟩ := (a _).mp ua
      obtain ⟨j,nj,ij⟩ := h.next ni
      obtain ⟨B,jb⟩ := fF.val nj
      exact ⟨j,B,nj,jb,(((eF _ _).mp jb).2 u).mpr ⟨uc,i,(ij _).mpr (.inr rfl),ti,p⟩⟩
    · rintro ⟨i,B,ni,ib,ub⟩
      exact reserve.more ((eF _ _).mp ib).2 a (h.natSub ni) _ ub
  refine ⟨F,fF,eF,gr,un,fun _ => ⟨?_,h.limitLe lm fF un gr a.domain⟩⟩
  intro lt i B ib
  obtain ⟨ni,b⟩ := (eF _ _).mp ib
  exact (h.massMono lm (reserve.more b a (h.natSub ni)) a.domain).trans lt

end IU846.Machine
