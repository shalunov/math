import IU844Count
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w i j k l n m a b c d e f g X Y Z : M}
set_option maxHeartbeats 23000000
set_option maxRecDepth 6800

theorem Product.unique (p : Product a b X) (q : Product a b Y)
    (zf : ZF M) : X = Y := zf.ext _ _ fun t => (p t).trans (q t).symm

theorem Product.flip (p : Product a b X) (q : Product b a Y) (zf : ZF M) :
    Equip X Y := by
  have dr : Internal₃ (fun i j t : M => Ordered j i t) := fun hi hj ht => FO.ordered hj hi ht
  have tt : ∀ i j, i ∈ᵐ a → j ∈ᵐ b → ∃! t, Ordered j i t := by
    intro i j _ _
    obtain ⟨t,ht⟩ := zf.ordered j i
    exact ⟨t,ht,fun _ h => zf.ordered_unique h ht⟩
  obtain ⟨f,gf,rep⟩ := zf.pairMap (R := fun i j t => Ordered j i t) dr p tt
  refine ⟨f,⟨⟨gf,?_⟩,?_⟩,?_⟩
  · intro s t _ h
    obtain ⟨i,j,ia,jb,_,o⟩ := (rep s t).1 h
    exact (q t).2 ⟨j,i,jb,ia,o⟩
  · intro t ty
    obtain ⟨j,i,jb,ia,o⟩ := (q t).1 ty
    obtain ⟨s,e⟩ := zf.ordered i j
    exact ⟨s,(p s).2 ⟨i,j,ia,jb,e⟩,(rep s t).2 ⟨i,j,ia,jb,e,o⟩⟩
  · intro s s' t h h'
    obtain ⟨_,_,_,_,e,o⟩ := (rep s t).1 h
    obtain ⟨_,_,_,_,e',o'⟩ := (rep s' t).1 h'
    obtain ⟨rfl,rfl⟩ := o.inj o'
    exact zf.ordered_unique e e'

theorem NMul.flip (p : NMul i j k) (zf : ZF M) : NMul j i k := by
  obtain ⟨X,hx,ex⟩ := p
  obtain ⟨Y,hy⟩ := zf.product j i
  exact ⟨Y,hy,ex.trans (hx.flip hy zf) zf⟩

theorem NMul.unique (p : NMul i j k) (q : NMul i j l) (zf : ZF M) (hw : Omega w)
    (kw : k ∈ᵐ w) (lw : l ∈ᵐ w) : k = l := by
  obtain ⟨X,hx,ex⟩ := p
  obtain ⟨Y,hy,ey⟩ := q
  obtain rfl := hx.unique hy zf
  exact ex.unique ey zf hw kw lw

theorem NMul.zero (zf : ZF M) (i : M) (e : EmptySet j) : NMul i j j := by
  refine ⟨j,?_,zf.equipSelf _⟩
  exact fun p => ⟨fun h => absurd h (e p),fun ⟨_,x,_,hx,_⟩ => absurd hx (e x)⟩

theorem ZF.column (zf : ZF M) (i j : M) :
    ∃ Y, Equip i Y ∧ ∀ y, y ∈ᵐ Y ↔ ∃ x, x ∈ᵐ i ∧ Ordered x j y := by
  have dr : Internal₂ (fun x y => Ordered x j y) := fun hx hy => FO.ordered hx (FO.const j) hy
  have tot : ∀ x, x ∈ᵐ i → ∃! y, Ordered x j y := by
    intro x _
    obtain ⟨y,hy⟩ := zf.ordered x j
    exact ⟨y,hy,fun _ h => zf.ordered_unique h hy⟩
  obtain ⟨f,gf,rep⟩ := zf.graphOf (fun x y => Ordered x j y) i dr tot
  obtain ⟨Y,hY⟩ := zf.collect _ i dr.diag tot
  refine ⟨Y,⟨f,⟨⟨gf,?_⟩,?_⟩,?_⟩,hY⟩
  · intro x y _ h
    exact (hY y).2 ⟨x,(rep x y).1 h⟩
  · intro y hy
    obtain ⟨x,hx,o⟩ := (hY y).1 hy
    exact ⟨x,hx,(rep x y).2 ⟨hx,o⟩⟩
  · intro x v y hx hv
    exact (((rep x y).1 hx).2.inj ((rep v y).1 hv).2).1

theorem NMul.succ (p : NMul i j k) (zf : ZF M) (hw : Omega w)
    (sj : Succ j b) (s : NAdd k i c) (cw : c ∈ᵐ w) : NMul i b c := by
  obtain ⟨X,hx,ex⟩ := p
  obtain ⟨Y,ey,hy⟩ := zf.column i j
  obtain ⟨Z,hz⟩ := zf.union₂ X Y
  have dis : Disj X Y := by
    intro t tx ty
    obtain ⟨_,l,_,lj,e⟩ := (hx t).1 tx
    obtain ⟨_,_,e'⟩ := (hy t).1 ty
    exact zf.not_mem_self j ((e.inj e').2 ▸ lj)
  refine ⟨Z,?_,s.equip zf hw cw ex ey dis hz⟩
  intro t
  rw [hz t,hx t,hy t]
  constructor
  · rintro (⟨u,v,ui,vj,e⟩|⟨u,ui,e⟩)
    · exact ⟨u,v,ui,sj.sub v vj,e⟩
    · exact ⟨u,j,ui,sj.mem,e⟩
  · rintro ⟨u,v,ui,vb,e⟩
    exact ((sj v).1 vb).imp (fun h => ⟨u,v,ui,h,e⟩) (fun h : v = j => ⟨u,ui,h ▸ e⟩)

theorem ZF.mulExists (zf : ZF M) (hw : Omega w) (iw : i ∈ᵐ w) (jw : j ∈ᵐ w) :
    ∃! k, k ∈ᵐ w ∧ NMul i j k := by
  let P := fun j => ∃ k, k ∈ᵐ w ∧ NMul i j k
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    repeat' first | apply FO.mul | in_step
  have ex : P j := by
    refine zf.inductionOn hw P dp (fun z e => ⟨z,zf.zmem hw e,NMul.zero zf i e⟩) ?_ j jw
    rintro a b _ sb ⟨x,xw,prod⟩
    obtain ⟨y,⟨yw,sum⟩,_⟩ := zf.addExists hw xw iw
    exact ⟨y,yw,prod.succ zf hw sb sum yw⟩
  obtain ⟨k,kw,pk⟩ := ex
  exact ⟨k,⟨kw,pk⟩,fun u h => h.2.unique pk zf hw h.1 kw⟩
end IU844
