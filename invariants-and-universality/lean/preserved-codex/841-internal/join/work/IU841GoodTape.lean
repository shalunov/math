import IU841SectionBound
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
variable {Z : M}

theorem heavySeq (h : d.Inputs K) (P p t m Z : M) :
    ∃ f, IU842.fn f (IU842.N d.w) (allY P) ∧
    ∀ (n : NatI h.zf) B, ap f n.val B → Heavy P p t m Z (grid h n 1).val B := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let R (i B : M) := ∃ e, gridCode d i d.o e ∧ Heavy P p t m Z e B
  have iff' (n : NatI h.zf) (B : M) : R n.val B ↔ Heavy P p t m Z (grid h n 1).val B := by
    have g (e : M) : gridCode d n.val d.o e ↔ e = (grid h n 1).val := by
      rw [← oneVal h.zf,gridCodeIff]
    exact ⟨fun ⟨e,v,b⟩ => (g e).mp v ▸ b,fun b => ⟨_,(g _).mpr rfl,b⟩⟩
  obtain ⟨f,ff,ef⟩ := z.assign d.w R (by fm) (allY P) (by
    intro i ni
    let n : NatI h.zf := ⟨i,ni⟩
    obtain ⟨B,b⟩ := z.sep P (fun y => ∃ A r, Fiber P p t Z y A ∧ IU842.G m A r ∧
      ¬ IU842.sub r (grid h n 1).val) (by fm)
    exact ⟨B,(iff' n B).mpr b,fun C a => z.ext fun y =>
      (((iff' n C).mp a) y).trans (b y).symm⟩)
    (fun _ _ _ ⟨_,_,b⟩ _ e => ((b _).mp e).1)
  exact ⟨f,ff,fun n B a => (iff' n B).mp ((ef _ _).mp a).2⟩

theorem goodTape (c : Paired h.zf P p t) (lm : IU842.law d.z d.w (allY P) m)
    (fair : FairMass h P m) (zero : ap m Z d.z) :
    ∃ y A, E y P ∧ Fiber P p t Z y A ∧ ap m A d.z := by
  have z := zf842 h.zf
  obtain ⟨f,ff,ef⟩ := heavySeq h P p t m Z
  obtain ⟨B,bp,un⟩ := (z.fullField P).unions f ff
  have bz := z.zeroUnion lm ff un bp (fun i H ih =>
    heavyZero c lm fair zero ⟨i,(ff.typed ih).1⟩ (ef _ _ ih))
  have ex : ∃ y, E y P ∧ ¬ E y B := by
    by_contra no
    have sub' : sub P B := fun y yp => Classical.byContradiction fun yb => no ⟨y,yp,yb⟩
    have eq := z.antisymm bp sub'
    subst B
    rw [fair 0 _ _ (z.cylEmpty _ d.z)] at bz
    have lt := (gridLt h 0 _ _).mpr zero_lt_one
    rw [gridZero,bz] at lt
    exact lt_irrefl _ lt
  obtain ⟨y,yp,yb⟩ := ex
  obtain ⟨A,fa⟩ := fiberExists h.zf P p t Z y
  have ap' : sub A P := fun _ sa => ((fa _).mp sa).1
  have az : mass z m A = 0 := by
    apply le_antisymm _ (Mass.nn _)
    apply NN.squeeze
    intro i
    rw [zero_add]
    apply le_trans _ (gridSmall h i)
    by_contra no
    obtain ⟨D,id'⟩ := ff.val i.nat
    exact yb ((un _).mpr ⟨_,D,i.nat,id',(ef i _ id' _).mpr
      ⟨yp,A,_,fa,z.atMass lm ap',no⟩⟩)
  have ma := z.atMass lm ap'
  rw [az] at ma
  exact ⟨y,A,yp,fa,ma⟩

theorem sections (h : d.Inputs K) (hl : d.fair L) (p t : M) (eo : d.evenOdd p t)
    (W : M) (_ : rel (el d.C) (el d.C) W)
    (join : d.AE L (fun x => ∃ s y, ap p x s ∧ ap t x y ∧ ap W s y)) :
    ∃ y, E y d.C ∧ d.AE L (fun s => ap W s y) := by
  obtain ⟨Z,_,lz,off⟩ := join
  have z := zf842 h.zf
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨p',t',pair,mp,mt⟩ := paired h c eo
  obtain ⟨l,cl⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have ll := (cl.law h (z.fullField d.C)).mp hl.1.1
  obtain ⟨m,lm,tr⟩ := push h.zf ll c.toSubset
  obtain ⟨U,iu⟩ := z.inverseExists (fn842.mpr c.toGraph) Z
  have rev : ∀ x y, ap g x y ↔ ap f y x :=
    fun _ _ => (c.reverse _ _).trans (c.forward _ _).symm
  have iu' := invOther c.toGraph c.toSubset rev (apTyped hl.1.1.1.1 lz).1 iu
  have uz := (tr _ _ _ (invInside c.toGraph iu) iu').mpr (cl.forward h lz (matchZero h))
  obtain ⟨y,A,yp,fa,az⟩ := goodTape pair lm (fairMass h hl c cl tr lm) uz
  obtain ⟨r,⟨rc,yr⟩,_⟩ := c.toGraph.2 y yp
  obtain ⟨B,ib⟩ := z.inverseExists (fn842.mpr c.toSubset) A
  have bz := cl.backward h ((tr _ _ _ (lm.1.typed az).1 ib).mp az) (matchZero h)
  obtain ⟨D,bd,dz,inc⟩ := borelNull h hl B bz
  refine ⟨r,rc,D,bd,dz,?_⟩
  intro s sc sd
  obtain ⟨a,⟨ap',sa⟩,_⟩ := c.toSubset.2 s sc
  obtain ⟨w,wp,wa,wy⟩ := pair.glue ap' yp
  obtain ⟨x,⟨xc,wx⟩,_⟩ := c.toGraph.2 w wp
  have xz : ¬ E x Z := fun q => sd (inc _ ((ib _).mpr ⟨a,sa,(fa a).mpr
    ⟨ap',w,(iu w).mpr ⟨x,wx,q⟩,wa,wy⟩⟩))
  obtain ⟨s',r',xs,xr,ws⟩ := off _ xc xz
  obtain ⟨b,⟨_,sb⟩,_⟩ := c.toSubset.2 s' (apTyped eo.1.1 xs).2
  obtain ⟨u,⟨_,ru⟩,_⟩ := c.toSubset.2 r' (apTyped eo.2.1.1 xr).2
  have xw := (rev _ _).mp wx
  obtain rfl := apUnique pair.left (mp _ _ _ _ xs xw sb) wa
  obtain rfl := apUnique pair.right (mt _ _ _ _ xr xw ru) wy
  obtain rfl := apUnique c.toGraph ((rev _ _).mpr sb) ((rev _ _).mpr sa)
  obtain rfl := apUnique c.toGraph ((rev _ _).mpr ru) yr
  exact ws

theorem tapeAnalysis (h : d.Inputs K) (hl : d.fair L) : d.TapeAnalysis L K :=
  ⟨ideals h hl K h.prior.1,rows h hl K h.prior.1,ordered h hl,
    changeTape h hl,sections h hl⟩
end
end IU841.Link
