import IU4102TreeComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def MaskMeets (E J J' j S T : V) : Prop :=
  ∀ k, k ∈ S → ∃ l, l ∈ T ∧ SameNode E J J' j k l

def ParentMeets (w a L W E J J' i k l : V) : Prop :=
  ((¬ ∃ j m, PhysicalParent w a L W i k j m) ∧ (¬ ∃ j n, PhysicalParent w a L W i l j n)) ∨
    ∃ j m n, PhysicalParent w a L W i k j m ∧ PhysicalParent w a L W i l j n ∧ SameNode E J J' j m n

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.mask (jf : val J j f) (jg : val J' j g) (sw : sub S w) (tw : sub T w) :
    SelectedMatch E j S T f g ↔ MaskMeets E J J' j S T := by
  constructor
  · intro sel k ks
    obtain ⟨x,kx⟩ := total (dgm.bank.typedAt dgm.left jf) (sw k ks)
    obtain ⟨l,y,lt,ly,e⟩ := sel k x ks kx
    exact ⟨l,lt,f,g,x,y,jf,jg,kx,ly,e⟩
  · intro hit k x ks kx
    obtain ⟨l,lt,m⟩ := hit k ks
    obtain ⟨y,ly⟩ := total (dgm.bank.typedAt dgm.right jg) (tw l lt)
    exact ⟨l,y,lt,ly,(dgm.readNode jf jg kx ly).mp m⟩

theorem ReadDiagrams.parent (ji : succ j i) (ip : val P i p)
    (pr : past J i S) (ps : past J' i T) :
    ParentKernel E p S T k l ↔ ParentMeets w a L W E J J' i k l := by
  have h := dgm.bank
  have left := h.parents i p k
  have right := h.parents i p l
  have plan := h.layout.plan i j p ip ji
  constructor
  · rintro (⟨no,no'⟩|⟨r,x,y,⟨m,f,km,rf,mx⟩,⟨n,g,ln,rg,ny⟩,e⟩)
    · exact .inl ⟨fun ⟨r,m,c⟩ => no ⟨r,m,(left r m ip).mpr c⟩,
        fun ⟨r,n,c⟩ => no' ⟨r,n,(right r n ip).mpr c⟩⟩
    · exact .inr ⟨r,m,n,(left r m ip).mp km,(right r n ip).mp ln,
        f,g,x,y,((valPast pr).mp rf).2,((valPast ps).mp rg).2,mx,ny,e⟩
  · rintro (⟨no,no'⟩|⟨r,m,n,km,ln,f,g,x,y,rf,rg,mx,ny,e⟩)
    · exact .inl ⟨fun ⟨r,m,c⟩ => no ⟨r,m,(left r m ip).mp c⟩,
        fun ⟨r,n,c⟩ => no' ⟨r,n,(right r n ip).mp c⟩⟩
    · have km' := (left r m ip).mpr km
      have ri := (ji r).mpr (plan.typed k r m km').2.1
      exact .inr ⟨r,x,y,⟨m,f,km',(valPast pr).mpr ⟨ri,rf⟩,mx⟩,
        ⟨n,g,(right r n ip).mpr ln,(valPast ps).mpr ⟨ri,rg⟩,ny⟩,e⟩

theorem ReadDiagrams.successor (H : ZF V) (ji : succ j i)
    (df : val D i f) (dg : val D' i g) (ks : val f k S) (lt : val g l T) :
    SameNode E J J' i k l ↔ MaskMeets E J J' j S T ∧ MaskMeets E J' J j T S ∧
      ParentMeets w a L W E J J' i k l := by
  have h := dgm.bank
  have ia := (typed dgm.lraw.family df).1
  have ja : le j a := .inl (dgm.height.1 i ia j (succMem ji))
  have gf := dgm.lraw.successor i j f df ji
  have gg := dgm.swap.lraw.successor i j g dg ji
  obtain ⟨v,jv⟩ := total dgm.leval.1 ia
  obtain ⟨v',jv'⟩ := total dgm.swap.leval.1 ia
  obtain ⟨x,kx⟩ := total (h.typedAt dgm.left jv) (typed gf ks).1
  obtain ⟨y,ly⟩ := total (h.typedAt dgm.right jv') (typed gg lt).1
  obtain ⟨p,ip⟩ := total h.layout.parents (show i ∈ a ∧ ∃ r, succ r i from ⟨ia,j,ji⟩)
  obtain ⟨g₀,jg⟩ := total h.first ja
  obtain ⟨g₁,jg'⟩ := total h.second ja
  obtain ⟨d,jd⟩ := total h.defaults ja
  obtain ⟨R,r,pr,jr,ax⟩ := h.specifiedRung H ia ji ip jg jg' jd dgm.left df jv kx
  obtain ⟨R',r',pr',jr',ay⟩ := h.specifiedRung H ia ji ip jg jg' jd dgm.right dg jv' ly
  have rp := evaluationPast dgm.height ia dgm.leval pr
  have rp' := evaluationPast dgm.height ia dgm.swap.leval pr'
  have ker := actualSuccessorSlotKernel H dgm.nats dgm.height dgm.ladders dgm.rows
    (.inl ia) ji h.defaults h.codes h.reads (h.layout.plan i j p ip ji)
    rp.family rp'.family rp.typedRows rp'.typedRows
    (fun u v m n ru sv => physicalParentRank H dgm.ladders h.spaced
      ((h.parents i p k u m ip).mp ru) ((h.parents i p l v n ip).mp sv))
    (h.tags j g₀ g₁ jg jg') gf gg (rp.typedRows j r jr) (rp'.typedRows j r' jr') ks lt ax ay
  have jf := ((valPast pr).mp jr).2
  have jf' := ((valPast pr').mp jr').2
  exact (dgm.readNode jv jv' kx ly).trans (ker.trans
    (and_congr (dgm.mask jf jf' (typed gf ks).2 (typed gg lt).2)
      (and_congr (dgm.swap.mask jf' jf (typed gg lt).2 (typed gf ks).2)
        (dgm.parent ji ip pr pr'))))


end IU4102.Native
