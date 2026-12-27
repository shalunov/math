import IU13BWActualImage

/-! The lifted map sends Y to a predicate agreeing with Y on the
entire requested lower level of the actual extension. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj} (w : Generic Q W)
variable {X x y p : M.obj}

def Agreement (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T Y K : (extension A g).obj) (V B δ D R κ : M.obj) :=
  let E := extension A g
  ∀ a, E.mem a (check A g δ) → ∀ θ, M.Ordinal θ → M.mem δ θ →
    ∃ t H N j X Z J, M.Ordinal t ∧ M.mem θ t ∧ levels M t H ∧ M.isTrans N ∧
      Elementary M (M.app H t) N j ∧ M.mem D (M.app H t) ∧ M.app j D = D ∧
      M.mem R (M.app H t) ∧ M.app j R = R ∧ M.mem V (M.app H t) ∧ M.mem B (M.app H t) ∧
      (∀ x, M.mem x (M.app V κ) → M.app j x = x) ∧
      Paired A g T (M.app H t) N j X Z J ∧ AtomicMap E X Z J ∧
      E.mem Y X ∧ E.mem (check A g κ) X ∧ E.app J (check A g κ) = check A g (M.app j κ) ∧
      (∀ x, E.mem x (check A g κ) → E.app J x = x) ∧
      E.mem a (E.app J (check A g κ)) ∧ E.sub (E.app K a) Z ∧
      ∀ x, E.mem x (E.app K a) → (E.mem x Y ↔ E.mem x (E.app J Y))

theorem lower (h : Inaccessible M δ) (v : levels M δ V)
    (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier) (d : M.mem b δ)
    (tf : LabelFilter A g f T) (o : LabelOrder A b f C.carrier C.edges)
    {K : (extension A g).obj} (k : levels (extension A g) (check A g δ) K)
    (ik : Inaccessible M κ) (kd : M.mem κ δ) (bk : M.mem b κ)
    (s : Stable C (M.app V δ) B) (vy : Value (extension A g) T (check A g B) Y)
    (up : UpTo A g T U V δ C.carrier C.edges B κ)
    (u : ∀ x, M.mem x (M.app V δ) → ((extension A g).mem (check A g x) U ↔
      ∃ y, (extension A g).mem y Y ∧ Value (extension A g) T (check A g x) y)) :
    Agreement A g T Y K V B δ C.carrier C.edges κ := by
  have wg := trace_generic A g C m inj o
  intro a ha θ ot dh
  obtain ⟨c,hc,q⟩ := bounded_names A g h v m inj d tf k a ha
  obtain ⟨z,hz,rfl⟩ := (old_members A g _ _).mp ha
  obtain ⟨p,hp,cp,zp⟩ := Dom.above_both h hc hz
  obtain ⟨l,ld,kl,pl⟩ := Dom.above_both h kd hp
  obtain ⟨_,L,labels,edge⟩ := labels_total M C.carrier κ
  obtain ⟨t,to',ht,r,lim,high⟩ := limit_height ot dh L
  obtain ⟨H,N,j,fv,n,e,mk,fix,tj,incl,low,md,fd,mr,fr,mb,ev⟩ :=
    up _ kl ld t to' (r.first to')
  have tx := fv.trans to' (at_top _ _)
  have mv := r.graph_mem to' fv v
  obtain ⟨_,vm⟩ := v.1
  have mt := Emb.edge_mem tx mv (vm.2 _ (at_top _ _)).2
  obtain ⟨X,Z,J,pair⟩ := pair_names A g tx n e.1 T
  obtain ⟨critical,below⟩ := critical_pairs A g o tf tx n e md fd labels (high _ fv) edge fix pair
  have fixed (p) (hp : Q.valid p) : M.app j p = p :=
    fix p (ik.1.1.1 _ bk _ (o.2.1 _ ((C.valid _).mpr hp)))
  have em := paired_embedding A g C wg to' lim fv n e md mr fr fixed (traced A g tf) pair
  have eq := map_at em.1 critical
  obtain ⟨yX,read⟩ := predicate_pair A g C wg to' lim fv n e md mr fr fixed
    (traced A g tf) pair mt mb (v.trans h.1.1 (at_top _ _)) s vy
  have sub := h.1.1.2.1 _ ld _ pl
  have move := (old_iff A g _ _).mpr (e.map_trans n mk ik.1.1.1 _ tj _ (sub _ zp))
  have cov := v.mono h.1.1 (below_top ld) (sub _ cp)
  refine ⟨t,H,N,j,X,Z,J,to',ht,fv,n,e,md,fd,mr,fr,mv,mb,low,pair,em,yX,
    (pair_domain em.1 critical).1,eq,fun _ hy => map_at em.1 (below _ hy),?_,?_,?_⟩
  · rw [eq]
    exact move
  · intro y hy
    obtain ⟨x,hx,lx⟩ := q y hy
    exact (pair.2.2.2.1 _).mpr ⟨x,sub_image (base A g) (fun _ k' => incl _ (cov _ k')) x hx,lx⟩
  · intro y hy
    obtain ⟨a,ma,va⟩ := q y hy
    obtain ⟨x,mx,rfl⟩ := (old_members A g _ _).mp ma
    have xl := cov _ mx
    have right := read x (cover_image v to' r fv n e ld incl x xl) y va
    have p' := (u x (v.mono h.1.1 (at_top _ _) ld x xl)).symm.trans (ev x xl)
    apply Iff.trans _ (p'.trans right.symm)
    exact ⟨fun hy' => ⟨_,hy',va⟩,fun ⟨_,hy',va'⟩ => va'.unique va ▸ hy'⟩

end IU13B1.SmallNames
