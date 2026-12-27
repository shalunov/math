import IU13BRankChallenge

/-! Analytic subsets of the tree-code space: literal projections of
closed subsets of Cantor × Baire in M. The second Cantor coordinate
is a dummy factor used only to reuse the checked product convergence
theorem. The projected witness in the result is in M's Baire space. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

def closed (M : ZFCModel.{u}) (Y R : M.obj) :=
  ∀ x f, real M x → M.mem f Y → ¬M.atPair R x f →
    ∃ n i, M.mem n M.omega ∧ M.mem i M.omega ∧
      ∀ y g, real M y → M.mem g Y → same M n x y → extendsAt M i f g → ¬M.atPair R y g

def analyticSet (M : ZFCModel.{u}) (A : M.obj) :=
  ∃ Y R, Baire M Y ∧ closed M Y R ∧ (∀ z, M.mem z R →
    ∃ x f, real M x ∧ M.mem f Y ∧ z = M.ordered x f) ∧
    ∀ x, M.mem x A ↔ real M x ∧ ∃ f, M.mem f Y ∧ M.atPair R x f

theorem first_coord (p : Sep.Space M P Y X) :
    ∃ H, M.Map H X (M.power M.omega) ∧
      ∀ x y f, Sep.entry M X x y f → M.app H (M.ordered (M.ordered x y) f) = x := by
  obtain ⟨Q,q⟩ := M.relate X (M.power M.omega) (M.env X)
    (fun a => ∃ y f, Sep.triple M (a 0) (a 1) y f) (by unfold Sep.triple; int16410)
  change M.Rel X (M.power M.omega) Q (fun z x => ∃ y f, Sep.triple M z x y f) at q
  obtain ⟨H,h,g⟩ := select q (fun z hz => by
    obtain ⟨x,y,f,hx,_,_,t⟩ := p.exists_entry hz
    exact ⟨x,hx,y,f,t⟩)
  refine ⟨H,h,?_⟩
  intro x y f v
  obtain ⟨_,_,r⟩ := g _ v
  exact (Sep.triple_same r (show Sep.triple M _ x y f from ⟨_,rfl,rfl⟩)).1

theorem expanded (p : Sep.Space M P Y X) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (a : closed M Y R) :
    ∃ S, M.sub S X ∧ closed_graph M P t Y S ∧
      ∀ x y f, real M x → real M y → M.mem f Y → (Sep.entry M S x y f ↔ M.atPair R x f) := by
  obtain ⟨S,q⟩ := M.relate P Y (M.env R)
    (fun u => ∃ x y, u 0 = M.ordered x y ∧ M.atPair (u 2) x (u 1)) (by int16410)
  have e (x y f) (hx : real M x) (hy : real M y) (hf : M.mem f Y) :
      Sep.entry M S x y f ↔ M.atPair R x f := by
    unfold Sep.entry
    rw [q.2 _ _ ((p.sq _).mpr ⟨x,y,hx,hy,rfl⟩) hf]
    constructor
    · rintro ⟨_,_,r,g⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) r
      exact g
    · exact fun h => ⟨_,_,rfl,h⟩
  refine ⟨S,fun z h => (p.carrier z).mpr (q.1 _ h),?_,e⟩
  intro z f hz hf bad
  obtain ⟨x,y,hx,hy,rfl⟩ := (p.sq _).mp hz
  obtain ⟨n,i,hn,hi,l⟩ := a x f hx hf (fun h => bad ((e _ _ _ hx hy hf).mpr h))
  obtain ⟨U,o,w⟩ := Sep.square_cylinder p top hn x y
  refine ⟨U,i,o,(w _ _ hx hy).mpr ⟨.self _ _ _,.self _ _ _⟩,hi,?_⟩
  intro z' g u hg m v
  obtain ⟨x',y',hx',hy',rfl⟩ := (p.sq _).mp (o.1 _ u)
  exact l _ _ hx' hg ((w _ _ hx' hy').mp u).1 m ((e _ _ _ hx' hy' hg).mp v)

theorem project_cluster (p : Sep.Space M P Y X)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U) (g : Linked M X G)
    (a : ∀ x y f, Sep.entry M X x y f → M.app H (M.ordered (M.ordered x y) f) = x)
    (h : M.Map H X (M.power M.omega)) (c : Sep.convergence M G x y f) :
    Cluster M t H G x := by
  intro D U u v i
  obtain ⟨n,hn,l⟩ := ((top _).mp v).2 _ i
  obtain ⟨B,b,k⟩ := c _ hn
  obtain ⟨x',y',f',m,r⟩ := Sep.meet_point p g u b
  have j : Sep.entry M X x' y' f' := g.2.1 _ b _ r
  refine ⟨_,m,(inv_iff h j).mpr ?_⟩
  rw [a x' y' f' j]
  exact l _ (p.members j).1 (k _ _ _ r).1

theorem analytic_bound (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (a : analyticSet M A) (well : ∀ x, M.mem x A → ¬branch M M.omega d x) :
    ∃ β, M.mem β M.omegaOne ∧ ∀ x, M.mem x A → ¬high M M.omega d x M.empty β := by
  obtain ⟨Y,R,y,r,_,z⟩ := a
  obtain ⟨P,q⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨X,l⟩ := M.cartesian P Y
  obtain ⟨t,p⟩ := cantor_topology M
  have s : Sep.Space M P Y X := ⟨q,y,l⟩
  obtain ⟨H,h,e⟩ := first_coord s
  obtain ⟨S,sub,b,k⟩ := expanded s p r
  obtain ⟨K,v,o⟩ := Sep.prefix_book s
  apply Classical.byContradiction
  intro no
  have u : tall M M.omega M.omegaOne d H S M.empty := by
    intro β hβ
    apply Classical.byContradiction
    intro fail
    refine no ⟨β,hβ,?_⟩
    intro x hx a
    obtain ⟨j,f,hf,g⟩ := (z _).mp hx
    have t := (k _ _ _ j j hf).mpr g
    have eq := e x x f (sub _ t)
    have u := (h.2 _ (sub _ t)).2
    rw [eq] at u
    exact fail ⟨_,x,t,u,a⟩
  obtain ⟨G,B,g,j,i,t,f⟩ := challenge w m inj p v sub u h
  obtain ⟨x,x',b',hx,hx',hb,c⟩ := Sep.point s g (o _ g j)
  have m : M.mem x A := by
    apply (z x).mpr
    refine ⟨hx,b',hb,(k _ _ _ hx hx' hb).mp ?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨U,n,op,mem,hn,no⟩ := b _ _ ((q _).mpr ⟨_,_,hx,hx',rfl⟩) hb bad
    obtain ⟨m,hm,a⟩ := Sep.window p op mem
    obtain ⟨δ,hδ,r,l⟩ := two_lengths hn hm
    obtain ⟨D,d,o⟩ := c _ hδ
    obtain ⟨j,k,u,v,w⟩ := Sep.meet_point s g i d
    obtain ⟨hj,hk,hu⟩ := s.members (g.2.1 _ d _ w)
    obtain ⟨w₁,w₂,w₃⟩ := o _ _ _ w
    exact no _ _ (a _ _ hj hk (w₁.restrict l) (w₂.restrict l))
      ((y _).mpr hu) (fun _ z => w₃ _ (r _ z)) (t _ v)
  exact well x m (f _ hx (project_cluster s p g e h c))

end Height
end IU13B.ModelBT.Wadge.Rank
