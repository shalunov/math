import IU13BLzFusion

/-! An internal Dedekind cut locates a first coordinate common to the
two chains. Only an internal Borel separator enters this cut. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b F G C A B K x y z : M.obj}

def LimitAt (M : ZFCModel.{u}) (t F x : M.obj) : Prop :=
  ∀ D U, M.mem D F → M.mem U t → M.mem x U → ∃ v, M.mem v D ∧ M.mem v U

def Low (M : ZFCModel.{u}) (order b F G a : M.obj) : Prop :=
  ∃ D E W, M.mem D F ∧ M.mem E G ∧ M.mem W b ∧ Miss M E W ∧
    ∀ x, M.mem x D → M.atPair order x a → M.mem x W

theorem low_set (L : Line M) (b F G : M.obj) :
    ∃ C, ∀ a, M.mem a C ↔ M.mem a L.X ∧ Low M L.order b F G a :=
  M.cut L.X (push L.order (push b (push F (M.env G))))
    (fun s => Low M (s 1) (s 2) (s 3) (s 4) (s 0)) (by unfold Low Miss; int16410)

theorem supremum (l : L.Valid) (s : M.sub C L.X) (n : ∃ a, M.mem a C)
    (u : ∃ a, M.mem a L.X ∧ ∀ z, M.mem z C → L.le z a) :
    ∃ x, M.mem x L.X ∧ (∀ a, L.lt a x → ∃ z, M.mem z C ∧ L.lt a z) ∧
      ∀ c, L.lt x c → ¬M.mem c C := by
  obtain ⟨x,m,h,d⟩ := l.complete C s n u
  refine ⟨x,m,?_,fun c r p => not_back l r (h _ p)⟩
  intro a g
  apply Classical.byContradiction
  intro bad
  refine not_back l g (d a (less l g).1 ?_)
  intro z j
  rcases l.total _ _ (s _ j) (less l g).1 with r|r|r
  · exact .inl r
  · exact .inr r
  · exact (bad ⟨z,j,r⟩).elim

theorem to_left (l : L.Valid) (a : M.mem x L.X) (d : M.mem y L.X) (n : ¬L.lt y x) :
    L.le x y := by
  rcases l.total x y a d with r|r|r
  · exact .inl r
  · exact .inr r
  · exact (n r).elim

theorem into_gap (l : L.Valid) (m : M.mem y L.X) (a : L.lt x z) (n : ¬L.lt y z) :
    L.lt x y := by
  rcases to_left l (less l a).2 m n with rfl|e
  · exact a
  · exact chain_lt l a e

theorem shared_limit (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (f : Side M L.X A K F) (g : Side M L.X B K G)
    (bad : ∀ D E, M.mem D F → M.mem E G → ¬Apart M b D E)
    (lower : ∃ D a, M.mem D F ∧ M.mem a L.X ∧ ∀ v, M.mem v D → L.lt a v)
    (upper : ∃ D a, M.mem D F ∧ M.mem a L.X ∧ ∀ v, M.mem v D → L.lt v a) :
    ∃ x, M.mem x L.X ∧ LimitAt M t F x ∧ LimitAt M t G x := by
  obtain ⟨C,h⟩ := low_set L b F G
  obtain ⟨D,a,m,n,p⟩ := lower
  obtain ⟨E,c,w,k,q⟩ := upper
  have lo : M.mem a C := (h _).mpr ⟨n,D,B,M.empty,m,g.start,s.sigma.empty,
    fun _ _ => M.laws.empty_spec _,fun _ t' d => (not_back l (p _ t') (.inr d)).elim⟩
  have hi (z) (hz : M.mem z C) : L.le z c := by
    obtain ⟨r,U,V,W,d,e,u,v,j⟩ := (h z).mp hz
    apply to_left l r k
    intro cz
    obtain ⟨S,o,su,se⟩ := f.chain U E d w
    exact bad _ _ o e ⟨W,u,fun x hx => j x (su _ hx) (chain_lt l (q _ (se _ hx)) cz),v⟩
  obtain ⟨x,hx,below,above⟩ := supremum l (fun _ y => ((h _).mp y).1)
    ⟨a,lo⟩ ⟨c,k,hi⟩
  have every (T) (ht : M.mem T t) (xt : M.mem x T) :
      (∀ S, M.mem S F → ∃ z, M.mem z S ∧ M.mem z T) ∧
      (∀ S, M.mem S G → ∃ z, M.mem z S ∧ M.mem z T) := by
    obtain ⟨u,v,_,hv,ux,xv,j⟩ := ((top _).mp ht).2 _ xt
    obtain ⟨z,zh,uz⟩ := below _ ux
    obtain ⟨_,I,J,W,i,j',ww,miss,edge⟩ := (h _).mp zh
    have high : ¬Low M L.order b F G v := fun d => above _ xv ((h _).mpr ⟨hv,d⟩)
    have key (y) (hy : M.mem y I) (y' : L.lt y v) (n' : ¬M.mem y W) : M.mem y T :=
      have m' := f.link.2.1 I i _ hy
      j _ m' (into_gap l m' uz (fun a' => n' (edge _ hy a'))) y'
    constructor
    · intro S hs
      obtain ⟨R,r,l',d⟩ := f.chain I S i hs
      apply Classical.byContradiction
      intro no
      exact high ⟨R,J,W,r,j',ww,miss,fun y hy a' => Classical.byContradiction
        fun n' => no ⟨y,d _ hy,key y (l' _ hy) a' n'⟩⟩
    · intro S hs
      obtain ⟨R,r,l',d⟩ := g.chain J S j' hs
      obtain ⟨U,p',jj⟩ := sum_borel s.sigma ww (s.opens _ ht)
      apply Classical.byContradiction
      intro no
      refine high ⟨I,R,U,i,r,p',fun y hy a' => ?_,fun y hy a' => (jj _).mpr ?_⟩
      · exact ((jj y).mp a').elim (miss _ (l' _ hy)) (fun t' => no ⟨y,d _ hy,t'⟩)
      · exact (Classical.em (M.mem y W)).elim Or.inl (fun n' => .inr (key y hy a' n'))
  exact ⟨x,hx,fun _ _ y v u => (every _ v u).1 _ y,fun _ _ y v u => (every _ v u).2 _ y⟩

end IU13B.ModelBT.Line.Lz
