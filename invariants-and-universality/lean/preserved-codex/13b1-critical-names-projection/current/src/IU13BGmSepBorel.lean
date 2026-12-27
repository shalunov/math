import IU13BGmSepClose

/-! Internal separation on the Cantor square. The argument applies to
every pair of disjoint closed projections in M. -/
namespace IU13B.ModelBT.Wadge.Sep
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {X P Y J Z A B C D R S T U V W F G K b t x y f i n m q : M.obj}

theorem common_branch (p : Space M P Y X) (top : ∀ W, M.mem W t ↔ CantorOpen M W)
    (s : SigmaOn M P b) (op : ∀ U, OpenSquare M P t U → M.mem U b)
    (r : closed_graph M P t Y R) (u : M.sub R X) (a : projects M P Y R A)
    (q : closed_graph M P t Y S) (v : M.sub S X) (d : projects M P Y S D)
    (bad : ¬Apart M b A D) :
    ∃ z f g, M.mem z P ∧ M.mem f Y ∧ M.mem g Y ∧ M.atPair R z f ∧ M.atPair S z g := by
  obtain ⟨B,lift,sg⟩ := lift_sigma p.carrier s
  have k : ¬Apart M B R S := fun h => bad (transfer lift a d h)
  obtain ⟨K,book,h⟩ := prefix_book p
  obtain ⟨F,G,l,m,no⟩ := fusion sg u v k book
  obtain ⟨x,y,f,hx,hy,hf,j,e⟩ := closed_side p top r l (h _ l.link l.meet)
  obtain ⟨x',y',g,hx',hy',hg,j',e'⟩ := closed_side p top q m (h _ m.link m.meet)
  obtain ⟨rfl,rfl⟩ := common_point p top op lift l.link m.link hx hy hx' hy' e e' no
  exact ⟨_,f,g,(p.sq _).mpr ⟨x,y,hx,hy,rfl⟩,hf,hg,j,j'⟩

theorem separate (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (top : ∀ W, M.mem W t ↔ CantorOpen M W) (y : Baire M Y)
    (s : SigmaOn M P b) (op : ∀ U, OpenSquare M P t U → M.mem U b)
    (a : analytic M P t Y A) (d : analytic M P t Y D) (disj : Miss M A D) :
    Apart M b A D := by
  obtain ⟨R,r,u,g⟩ := a
  obtain ⟨S,q,v,h⟩ := d
  obtain ⟨X,p⟩ := M.cartesian P Y
  have space : Space M P Y X := ⟨z,y,p⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,f,k,hj,hf,hk,l,m⟩ := common_branch space top s op r
    (fun _ e => (p _).mpr (u _ e)) g q (fun _ e => (p _).mpr (v _ e)) h bad
  exact disj j ((g _).mpr ⟨hj,f,hf,l⟩) ((h _).mpr ⟨hj,k,hk,m⟩)

theorem borel_separator (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (top : ∀ W, M.mem W t ↔ CantorOpen M W) (y : Baire M Y)
    (a : analytic M P t Y A) (d : analytic M P t Y D) (disj : Miss M A D) :
    ∃ U, BorelSquare M P t U ∧ M.sub A U ∧ Miss M D U := by
  obtain ⟨o,b,h,s,g⟩ := square_events M P t
  obtain ⟨U,u,l,k⟩ := separate z top y s.sigma (fun _ q => s.opens _ ((h _).mpr q)) a d disj
  exact ⟨U,(g _).mp u,l,k⟩

theorem complementary (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (top : ∀ W, M.mem W t ↔ CantorOpen M W) (y : Baire M Y)
    (c : complement M P A D) (a : analytic M P t Y A) (d : analytic M P t Y D) :
    BorelSquare M P t A := by
  obtain ⟨U,u,l,k⟩ := borel_separator z top y a d (fun _ e m => ((c _).mp m).2 e)
  have h : U = A := M.laws.ext _ _ fun i => ⟨fun v => Classical.byContradiction
    (fun e => k i ((c _).mpr ⟨u.1 i v,e⟩) v),l i⟩
  exact h ▸ u

end IU13B.ModelBT.Wadge.Sep
