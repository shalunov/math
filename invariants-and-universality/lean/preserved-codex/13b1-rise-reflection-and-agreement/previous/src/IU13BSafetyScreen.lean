import IU13BSafetyLocal

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

def Screen (M : ZFCModel.{0}) (i n a b c d z : M.obj) :=
  M.sub a n ∧ M.sub b i ∧ M.sub c b ∧ M.sub d b ∧
    ∃ j k l, j = M.ordered a b ∧ k = M.ordered c d ∧ l = M.ordered j k ∧ z = M.ordered i l

def Shape (M : ZFCModel.{0}) (o z : M.obj) (later : Prop) :=
  ∃ i n a b c d, M.mem i o ∧ ((later ∧ n = M.succ i) ∨ (¬later ∧ n = i)) ∧ Screen M i n a b c d z

theorem shape_iff {later : Prop} :
    token M M.omega S later ↔ ∀ z, M.mem z S → Shape M M.omega z later := by
  constructor
  · intro k z hz
    obtain ⟨i,n,a,b,c,d,j,l,m,u,w,y,v,h,s,t⟩ := k z hz
    exact ⟨i,n,a,b,c,d,u,w,y,v,h,s,j,l,m,t⟩
  intro k z hz
  obtain ⟨i,n,a,b,c,d,u,w,y,v,h,s,j,l,m,t⟩ := k z hz
  exact ⟨i,n,a,b,c,d,j,l,m,u,w,y,v,h,s,t⟩

theorem boards (M : ZFCModel.{0}) (later : Prop) :
    ∃ T, token M M.omega T later ∧ ∀ z, Shape M M.omega z later → M.mem z T := by
  obtain ⟨B,_,h⟩ := histories M
  have dl : M.D (fun _ => later) := by
    by_cases v : later
    · exact (D.equal M 0 0).congr (fun _ => iff_of_true rfl v)
    exact ⟨.bot,fun _ => iff_of_false id v⟩
  have test (o z : Nat) : M.D (fun s => Shape M (s o) (s z) later) := by
    unfold Shape Screen
    repeat first | exact dl | apply D.orderedEq | apply D.succEq | apply D.sub | apply D.equal |
      apply D.atom | apply D.neg | apply D.both | apply D.either | apply D.some
  obtain ⟨T,t⟩ := M.cut B (M.env M.omega) _ (test 1 0)
  change ∀ z, M.mem z T ↔ M.mem z B ∧ Shape M M.omega z later at t
  refine ⟨T,shape_iff.mpr (fun _ e => ((t _).mp e).2),?_⟩
  intro z u
  have k : token M M.omega (M.singleton z) later := shape_iff.mpr fun a l =>
    (show a = z from ((M.laws.pair_spec _ _ _).mp l).elim id id).symm ▸ u
  exact (t _).mpr ⟨h _ _ k _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),u⟩

def View (M : ZFCModel.{0}) (i n x e u v z : M.obj) :=
  ∃ a b c d j k l, part M n x a ∧ part M i e b ∧ part M i u c ∧ part M i v d ∧
    j = M.ordered a b ∧ k = M.ordered c d ∧ l = M.ordered j k ∧ z = M.ordered i l

theorem view_exists (hi : M.mem i M.omega) (hn : M.mem n M.omega) (x e u v : M.obj) :
    ∃ z, View M i n x e u v z := by
  obtain ⟨a,_,r⟩ := truncate hn x
  obtain ⟨b,_,s⟩ := truncate hi e
  obtain ⟨c,_,t⟩ := truncate hi u
  obtain ⟨d,_,w⟩ := truncate hi v
  exact ⟨_,a,b,c,d,_,_,_,r,s,t,w,rfl,rfl,rfl,rfl⟩

theorem view_shape {later : Prop} (w : View M i n x e u v z) (hi : M.mem i M.omega)
    (h : (later ∧ n = M.succ i) ∨ (¬later ∧ n = i)) (su : M.sub u e) (sv : M.sub v e) :
    Shape M M.omega z later := by
  obtain ⟨a,b,c,d,j,k,l,p,q,r,s,t⟩ := w
  refine ⟨i,n,a,b,c,d,hi,h,fun _ m => ((p _).mp m).1,fun _ m => ((q _).mp m).1,?_,?_,j,k,l,t⟩
  · intro y hy
    obtain ⟨l',z'⟩ := (r y).mp hy
    exact (q _).mpr ⟨l',su _ z'⟩
  intro y hy
  obtain ⟨l',z'⟩ := (s y).mp hy
  exact (q _).mpr ⟨l',sv _ z'⟩

theorem part_unique {a'} (s : part M n x a) (t : part M n x a') : a = a' :=
  M.laws.ext _ _ fun z => (s z).trans (t z).symm

theorem at_view (S : M.obj) (w : View M i n x e u v z) :
    playBit M S i n x e u v ↔ M.mem z S := by
  obtain ⟨a,b,c,d,_,_,_,p,q,r,s,rfl,rfl,rfl,rfl⟩ := w
  refine ⟨?_,fun t => ⟨a,b,c,d,_,_,_,p,q,r,s,rfl,rfl,rfl,t⟩⟩
  rintro ⟨_,_,_,_,_,_,_,p',q',r',s',rfl,rfl,rfl,t⟩
  rwa [part_unique p p',part_unique q q',part_unique r r',part_unique s s']

end IU13B.ModelBT.Wadge.Safety
