import IU11122CutBrackets

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def pathAt (V : ZFCModel.{0}) (e a b : V.obj) := V.app e (V.ordered a b)

def PathFamily (V : ZFCModel.{0}) (S T f e : V.obj) :=
  ∀ a b, V.mem a T → V.mem b T → V.sub a b → CutPath V S f a b (pathAt V e a b)

def FollowsPaths (V : ZFCModel.{0}) (S T e g : V.obj) :=
  ∀ x, V.mem x S → ∀ a b, Bracket V T x a b → V.app g x = V.app (pathAt V e a b) x

theorem collect_paths (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (mf : V.Map f S S) (st : V.sub T S) :
    ∃ e X Y, V.Map e X Y ∧ V.Product T T X ∧ PathFamily V S T f e := by
  obtain ⟨Q,sq⟩ := signed_pool V
  obtain ⟨X,pr⟩ := V.cartesian T T
  obtain ⟨Y,sp⟩ := V.map_space S S
  obtain ⟨r,hr⟩ := V.relate X Y (push S (push Q (V.env f))) (fun s =>
    ∃ x y, s 0=V.ordered x y ∧ (V.sub x y → PathEntry V (s 2) (s 3) (s 4) x y (s 1)))
    (by repeat' first | apply dPathEntry | apply D.orderedEq | apply D.some | apply D.both | apply D.imp | apply D.sub)
  change V.Rel X Y r (fun t g => ∃ x y, t=V.ordered x y ∧ (V.sub x y → PathEntry V S Q f x y g)) at hr
  obtain ⟨e,me,re⟩ := select hr (by
    intro t mt
    obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mt
    by_cases le : V.sub x y
    · obtain ⟨g,p⟩ := cut_path hs mf (st _ mx) (st _ my) le
      exact ⟨_,(sp _).mpr p.1.1,_,_,rfl,fun _ =>
        (path_entry_iff sq mf p.1.1 (st _ mx) (st _ my)).mpr p⟩
    exact ⟨_,(sp _).mpr mf,_,_,rfl,fun s => (le s).elim⟩)
  refine ⟨_,_,_,me,pr,?_⟩
  intro a b ma mb ab
  have m := (pr _).mpr ⟨_,_,ma,mb,rfl⟩
  obtain ⟨x,y,eq,p⟩ := re _ m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  exact (path_entry_iff sq mf ((sp _).mp (me.2 _ m).1) (st _ ma) (st _ mb)).mp (p ab)

theorem assemble_paths (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (mf : V.Map f S S) (mt : V.mem t T) :
    ∃ e g, PathFamily V S T f e ∧ V.Map g S S ∧ FollowsPaths V S T e g := by
  have st : V.sub T S := fun _ m => ((dif _).mp m).1
  obtain ⟨e,X,Y,me,pr,paths⟩ := collect_paths hs mf st
  obtain ⟨r,hr⟩ := V.relate S S (push T (V.env e)) (fun s =>
    ∃ a b h, Bracket V (s 2) (s 0) a b ∧ Entry V (s 3) a b h ∧ V.atPair h (s 0) (s 1))
    (by repeat' first | apply dBracket | apply dEntry | apply D.some | apply D.both | apply D.atPair)
  change V.Rel S S r (fun x y => ∃ a b h, Bracket V T x a b ∧ Entry V e a b h ∧ V.atPair h x y) at hr
  obtain ⟨g,mg,read⟩ := select hr (by
    intro x mx
    obtain ⟨a,b,br⟩ := make_bracket hs op dif mx mt
    have p := paths _ _ br.1 br.2.1 br.ordered
    have entry := (me.2 _ ((pr _).mpr ⟨_,_,br.1,br.2.1,rfl⟩)).2
    exact ⟨_,(p.1.1.2 _ mx).1,_,_,_,br,entry,(p.1.1.2 _ mx).2⟩)
  refine ⟨_,_,paths,mg,?_⟩
  intro x mx a b br
  obtain ⟨i,j,h,br',eh,ey⟩ := read _ mx
  obtain ⟨rfl,rfl⟩ := Bracket.unique ((hs _).mp mx) ((hs _).mp (st _ br.1)) br br'
  have eq : pathAt V e a b = h := map_at me eh
  rw [← eq] at ey
  exact (map_at (paths _ _ br.1 br.2.1 br.ordered).1.1 ey).symm

theorem follows_on (paths : PathFamily V S T f e) (trace : FollowsPaths V S T e g)
    (mx : V.mem x S) (xt : V.mem x T) : V.app g x = V.app f x := by
  have refl : V.sub x x := fun _ m => m
  have br : Bracket V T x x x :=
    ⟨xt,xt,fun _ _ h => ⟨h,refl⟩,fun _ _ h => ⟨h,refl⟩,.inl rfl⟩
  exact (trace _ mx _ _ br).trans (paths _ _ xt xt refl).2.1

end
end IU11122
